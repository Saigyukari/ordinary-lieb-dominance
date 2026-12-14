# Timestamps for the ordinary Lieb drafts

The RFC 3161 token for the [original 14-page candidate proof](../milestones/lieb_completion_draft.pdf) records **December 11, 2026 at 16:24:26.383344 PST**. The same instant was December 12 at 00:24:26.383344 UTC and 08:24:26.383344 in Shanghai. OpenAI Media Service signed the C2PA creation assertion `2026-12-12T00:24:25.988187Z`.

The draft reports a computer-assisted argument conditional on earlier lemmas. The reported completion of the numerical checks at 16:19:36 PST and the later Lean audits are separate events. The timestamp covers the draft’s signature. It cannot establish when those computations finished or when the Lean proof was complete.

## Nine distinct records

Each link opens the original timestamp token extracted from the corresponding PDF. The [CSV](timestamps.csv) includes signed creation times, Pacific and Shanghai times, serial numbers, and SHA-256 hashes of the original PDFs and tokens. The review has a short label to keep its source material private.

| Record | Timestamp in UTC | Pacific time (PST) |
|---|---|---|
| [lieb_bridge](records/lieb_bridge.tst.der) | 2026-12-09 14:20:37.095109 | 2026-12-09 06:20:37.095109 |
| [lieb_columns](records/lieb_columns.tst.der) | 2026-12-09 15:38:05.338310 | 2026-12-09 07:38:05.338310 |
| [lieb_cutoff](records/lieb_cutoff.tst.der) | 2026-12-09 16:20:17.123851 | 2026-12-09 08:20:17.123851 |
| [lieb_mixed](records/lieb_mixed.tst.der) | 2026-12-09 19:14:40.441500 | 2026-12-09 11:14:40.441500 |
| [lieb_next](records/lieb_next.tst.der) | 2026-12-09 20:31:51.002010 | 2026-12-09 12:31:51.002010 |
| [review](records/review.tst.der) | 2026-12-10 09:13:20.431431 | 2026-12-10 01:13:20.431431 |
| [lieb_matching](records/lieb_matching.tst.der) | 2026-12-11 21:34:22.464943 | 2026-12-11 13:34:22.464943 |
| [lieb_rectangles](records/lieb_rectangles.tst.der) | 2026-12-11 22:21:43.086090 | 2026-12-11 14:21:43.086090 |
| [lieb_completion_draft](records/lieb_completion_draft.tst.der) | 2026-12-12 00:24:26.383344 | 2026-12-11 16:24:26.383344 |

## What readers can verify

Each `.tst.der` file contains an RFC 3161 token. Its matching `.cbor` file contains the exact message whose hash the token covers, reconstructed from the PDF’s C2PA signature. Anyone can verify the token signature and message hash against the root certificate included in the token. **This check assumes that root.** It provides no independent authentication of the timestamp authority.

We also checked the nine original PDFs locally. The document hashes matched their C2PA claims, and the signing credential for OpenAI Media Service verified against the [pinned C2PA trust lists](https://github.com/c2pa-org/conformance-public/tree/4932607d0fb7355f33ed8521abaeb50d9a3b66e1/trust-list). Each result included both `timeStamp.validated` and `timeStamp.untrusted`. The timestamp matched the signed claim, but the separate timestamp authority lacked a trusted chain under those lists. See the [C2PA validation codes](https://spec.c2pa.org/specifications/specifications/2.1/specs/C2PA_Specification.html).

The detached records omit PDF text and pages. Checking a file hash, the creation assertion and the relationship between a token and its document requires the original signed PDF. The [two proof milestones](../milestones/) distinguish the signed December 11 draft from the later manuscripts and Lean proof.

## Inspect the completion token

From the repository root on `main`, use OpenSSL to display the token fields. Expect serial `0x4F44CD5326CDD54A` and time `Dec 12 00:24:26.383344 2026 GMT`.

```sh
openssl ts -reply -token_in -in timestamps/records/lieb_completion_draft.tst.der -text
```

## Verify all nine detached records

We tested these commands with Python 3.13 and OpenSSL 3.5.1 on Linux. The [checker](verify.py) compares the times, serials and token hashes with the table, then asks OpenSSL to verify each token against its message.

```sh
work=$(mktemp -d)
python3 -m venv "$work/env"
"$work/env/bin/python" -m pip install asn1crypto==1.5.1
"$work/env/bin/python" timestamps/verify.py
```

## Verify the signed December 11 draft

From the repository root on `main`, run the following commands to check the original signed completion draft. They fetch the two public trust lists at a fixed revision. The script checks their SHA-256 digests and reads the PDF locally with remote manifest and OCSP fetching disabled.

```sh
pdf=milestones/lieb_completion_draft.pdf
work=$(mktemp -d)
python3 -m venv "$work/env"
"$work/env/bin/python" -m pip install asn1crypto==1.5.1 c2pa-python==0.39.1 cbor2==6.3.0 pypdf==6.11.0
base=https://raw.githubusercontent.com/c2pa-org/conformance-public/4932607d0fb7355f33ed8521abaeb50d9a3b66e1/trust-list
for f in C2PA-TRUST-LIST.pem C2PA-TSA-TRUST-LIST.pem; do
  curl -fsSL "$base/$f" -o "$work/$f"
done
"$work/env/bin/python" timestamps/verify.py --trust-dir "$work" "$pdf"
```

The standalone completion draft has SHA-256 `1e33c62f7126757b18821fed079e044c7e1b05277e84b3d26183eeefc3506883`. The original computation archive contains a different copy without the embedded credential.
