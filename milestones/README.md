# From the December 11 draft to the Lean proof

| Milestone | Original work | How to check it |
|---|---|---|
| December 11, 2026 · computer-assisted argument | [Signed 14-page draft](lieb_completion_draft.pdf) | [Verify the original PDF](../timestamps/README.md#verify-the-signed-december-11-draft) · [Replay the finite calculations](../README.md#optional-historical-replay) |
| December 12, 2026 · all-order Lean proof | [Final theorem](../lean/OrdinaryLieb/Dominance.lean#L66) · [Download the complete release sources](https://github.com/Saigyukari/ordinary-lieb-dominance/archive/refs/tags/v0.1.0.zip) | [Rebuild both Lean projects](../README.md#reproduce-the-proof) · [First successful GitHub run](https://github.com/Saigyukari/ordinary-lieb-dominance/actions/runs/49318346960) |

The dates above use Pacific time. Both milestones concern ordinary immanants of the full symmetric group.

## 1. The computer-assisted argument

At **16:19:36 PST on December 11** (December 12, 00:19:36 UTC), an internal run reported that every remaining check for orders 311–5,380 had passed. The draft *An all-order argument for ordinary permanental dominance* combined that calculation with earlier reductions and estimates. Page 2 lists the mathematical inputs. Pages 13–14 describe the coverage and how to reproduce it. The resulting all-order argument was conditional on those inputs.

The PDF here preserves the original bytes, including the C2PA signature by OpenAI Media Service. Its RFC 3161 token records **16:24:26.383344 PST** (December 12, 00:24:26.383344 UTC). The token covers the document signature. The earlier computation time comes from the internal record. The [verification notes](../timestamps/) explain why the document signer is trusted while independent trust in the timestamp authority remains unresolved.

Check the original file from the repository root on `main` with

```sh
echo '1e33c62f7126757b18821fed079e044c7e1b05277e84b3d26183eeefc3506883  milestones/lieb_completion_draft.pdf' | sha256sum -c -
```

## 2. The all-order Lean proof

The continuation replaced the finite calculation with two arguments covering all orders. A [uniform estimate](../lean/OrdinaryLieb/WindowDominance.lean) controls diagrams in a specified range of heights and widths. [Outside that range](../lean/OrdinaryLieb/AllWidths.lean), a tensor estimate rules out a counterexample of least height. The [mathematical manuscript](../exchange_and_dilution.pdf) develops the argument, and the [physics companion](../physics_of_dilution.pdf) explains how exchange and dilution led to it.

The earliest successful all-order audit we located in local records was at **06:14:31 PST on December 12** (14:14:31 UTC). It included `OrdinaryLieb.ordinaryDominance` and `OrdinaryLieb.lieb`. We then added the explicit irreducible formulation with both permutation sums. The clean build and audit containing `OrdinaryLieb.lieb_irreducible` finished at **06:20:32 PST** (14:20:32 UTC). These times come from local records. The PDF credential does not date the Lean work.

The [formal statement](../lean/Audit.lean#L7-L12) covers every finite label set, every complex Hermitian positive semidefinite matrix and every irreducible complex representation of its full permutation group. Lean checks it without the December 11 calculation or any external certificate hypothesis. The audit reports

```text
'OrdinaryLieb.lieb_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 381 project modules including the entry module.
Axiom audit passed for 6179 project theorems.
```

The [public release](https://github.com/Saigyukari/ordinary-lieb-dominance/releases/tag/v0.1.0) followed on December 14 at 14:48:51 UTC. Its [source commit](https://github.com/Saigyukari/ordinary-lieb-dominance/commit/8dd3cab914ef900a43c5a4c3ccfb039dfaf1216d) includes the core proof and a supplement covering equality. The first GitHub-hosted run used identical Lean directories and passed both audits. The supplement covered a further 402 theorem declarations in 27 modules.

After [building the pinned release](../README.md#reproduce-the-proof), run these commands from its root to compare the core audit output with the preserved December 12 result.

```sh
set -e
out=$(mktemp)
(cd lean && lake env lean Audit.lean) > "$out"
tail -n 3 "$out"
echo "f6bb1fb610cabd93ae9ba4d7fa008e9a10f46ab2bf434ba60ff7542e190d596a  $out" | sha256sum -c -
```

A matching digest establishes byte-for-byte agreement of the audit outputs. The GitHub run supplies a separate public record of the build date.
