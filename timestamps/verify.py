"""Check the detached RFC 3161 records and optionally compare original PDFs."""
import argparse
import csv
import io
import re
import struct
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path
from zoneinfo import ZoneInfo

from asn1crypto import cms, pem, tsp

HERE = Path(__file__).resolve().parent
TSA_ROOT = "e128fe87de1401a8ef2ed7accaa16f6cb2fcc13ce18a87ae3cdd7ac55573462e"
REV = "4932607d0fb7355f33ed8521abaeb50d9a3b66e1"
LISTS = [
    ("manifest", "C2PA-TRUST-LIST.pem", "62673a9e68e30f953eda65b4171e980ee111e1f12385989b1230fdfe787bfae8"),
    ("tsa", "C2PA-TSA-TRUST-LIST.pem", "eca8347ee71e31d226e00c85b15aca356116fefe6c26ed8c0ee1f954115b1990"),
]


def check_token(row, temp):
    name = row["record"]
    if not re.fullmatch("[a-z_]+", name):
        raise ValueError("Invalid record name")
    token = HERE / "records" / (name + ".tst.der")
    message = HERE / "records" / (name + ".cbor")
    raw = token.read_bytes()
    if sha256(raw).hexdigest() != row["token_sha256"]:
        raise ValueError(f"{name} token digest mismatch")
    signed = cms.ContentInfo.load(raw, strict=True)["content"]
    info = tsp.TSTInfo.load(signed["encap_content_info"]["content"].contents).native
    when = info["gen_time"]
    fields = {
        "token_serial": hex(info["serial_number"]),
        "timestamp_UTC": when.isoformat().replace("+00:00", "Z"),
        "timestamp_Pacific": when.astimezone(ZoneInfo("America/Los_Angeles")).isoformat(),
        "timestamp_Shanghai": when.astimezone(ZoneInfo("Asia/Shanghai")).isoformat(),
    }
    for key, value in fields.items():
        if row[key] != value:
            raise ValueError(f"{name} {key} mismatch")
    # The root comes from the token. This checks internal consistency only.
    root, = [c.chosen for c in signed["certificates"] if c.chosen.sha256.hex() == TSA_ROOT]
    anchor = temp / "embedded-root.pem"
    anchor.write_bytes(pem.armor("CERTIFICATE", root.dump()))
    subprocess.run(["openssl", "ts", "-verify", "-token_in", "-in", token, "-data", message,
                    "-attime", str(int(when.timestamp())), "-CAfile", anchor],
                   check=True, stdout=subprocess.DEVNULL)
    print(f"{name}  {fields['timestamp_UTC']}  token and message verified with embedded root")


def context(folder):
    import c2pa
    anchors = []
    for kind, name, digest in LISTS:
        data = (folder / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected trust list digest for {name}")
        url = f"https://raw.githubusercontent.com/c2pa-org/conformance-public/{REV}/trust-list/{name}"
        anchors.append(dict(trust_kind=kind, trust_uri=url, trust_anchors=data.decode()))
    return c2pa.Context.from_dict({
        "trust": {"anchors": anchors},
        "verify": {"verify_after_reading": True, "verify_trust": True,
                   "fetch_remote_manifests": False, "ocsp_fetch": False}})


def signatures(data):
    """Walk the explicitly sized JUMBF boxes in these nine attachments."""
    import cbor2
    while data:
        size, kind = struct.unpack_from(">I4s", data)
        if not 8 <= size <= len(data):
            raise ValueError("Unexpected JUMBF box size")
        content, data = data[8:size], data[size:]
        if kind == b"jumb":
            yield from signatures(content)
        elif kind == b"cbor":
            item = cbor2.loads(content)
            if isinstance(item, cbor2.CBORTag) and item.tag == 18:
                yield item.value


def check_pdf(path, rows, ctx):
    import json
    import c2pa
    import cbor2
    from pypdf import PdfReader

    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    row, = [r for r in rows if r["pdf_sha256"] == digest]
    name = row["record"]
    attachment, = PdfReader(io.BytesIO(raw)).attachments["Content Credentials"]
    (protected, headers, _, signature), = signatures(attachment)
    token, = headers["sigTst2"]["tstTokens"]
    message = cbor2.dumps(["CounterSignature", protected, b"", cbor2.dumps(signature)])
    if (token["val"] != (HERE / "records" / (name + ".tst.der")).read_bytes() or
            message != (HERE / "records" / (name + ".cbor")).read_bytes()):
        raise ValueError(f"{name} detached record differs from PDF")
    with c2pa.Reader("application/pdf", io.BytesIO(raw), context=ctx) as reader:
        data = json.loads(reader.json())
    manifest = data["manifests"][data["active_manifest"]]
    created, = [a["when"] for item in manifest["assertions"] if item["label"] == "c2pa.actions.v2"
                for a in item["data"]["actions"] if a["action"] == "c2pa.created"]
    status = data["validation_results"]["activeManifest"]
    passed = {v["code"] for v in status["success"]}
    needed = {"claimSignature.validated", "signingCredential.trusted",
              "assertion.dataHash.match", "assertion.hashedURI.match", "timeStamp.validated"}
    if (status.get("failure") or data["validation_state"] != "Trusted" or not needed <= passed
            or manifest["signature_info"]["common_name"] != "OpenAI Media Service"
            or created != row["signed_creation_UTC"]):
        raise ValueError(f"{name} failed PDF verification: {status}")
    codes = sorted(v["code"] for values in status.values() for v in values
                   if v["code"].startswith("timeStamp."))
    print(f"{name}  PDF, signer and signed creation time verified  {' '.join(codes)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trust-dir", type=Path, help="Directory with both pinned PEM lists")
    parser.add_argument("pdf", type=Path, nargs="*", help="Original signed PDF files")
    args = parser.parse_args()
    if args.pdf and not args.trust_dir:
        parser.error("PDF verification requires --trust-dir")
    with (HERE / "timestamps.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    if len(rows) != 9 or len({row['record'] for row in rows}) != 9:
        raise ValueError("Expected nine distinct records")
    with tempfile.TemporaryDirectory() as temp:
        for row in rows:
            check_token(row, Path(temp))
    print("The embedded root cannot establish independent TSA trust.")
    if args.pdf:
        ctx = context(args.trust_dir)
        for pdf in args.pdf:
            check_pdf(pdf, rows, ctx)
    else:
        print("No PDF supplied. Document hashes and signed creation assertions were not checked.")


if __name__ == "__main__":
    main()
