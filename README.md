# Lieb’s permanental dominance conjecture for ordinary immanants

For every $n\ge 1$, every complex Hermitian positive semidefinite $n\times n$ matrix $A$, and every irreducible complex character $\chi$ of the full symmetric group $S_n$,

$$
\frac{1}{\chi(1)}\sum_{\sigma\in S_n}\chi(\sigma)\prod_{i=1}^n A_{i,\sigma(i)}
\;\le\; \operatorname{per} A
=\sum_{\sigma\in S_n}\prod_{i=1}^n A_{i,\sigma(i)} .
$$

[Mathematical proof · 41 pages](exchange_and_dilution.pdf) · [Physics companion · 18 pages](physics_of_dilution.pdf) · [Lean theorem](lean/OrdinaryLieb/Dominance.lean) · [Equality cases](supplement/LiebFurther/AllEquality.lean)

## What v0.1.0 verifies

Lean proves the inequality end to end for every finite label set, including the empty set, and every rank. The theorem `OrdinaryLieb.lieb_irreducible` writes out both sums. The complex order means the difference is real and nonnegative. The supplement proves equality precisely for a trivial representation, a diagonal matrix, or a zero diagonal entry. The scope is ordinary immanants of the full symmetric group. Arbitrary subgroup characters are outside this result.

The [core audit](lean/Audit.lean) checks the statement directly and reports

```text
'OrdinaryLieb.lieb_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The project-wide audits passed for 6,179 core and 402 supplemental theorem declarations, including generated ones. The Lean proof uses no external finite certificates. Its formal statements are the verified results. The shorter manuscript derivations and physical interpretations remain subject to review.

## Reproduce the proof

Install Git and [Elan](https://github.com/leanprover/elan). The first run needs network access. The [toolchain](lean/lean-toolchain) pins Lean 4.37.0-rc2. The [core](lean/lake-manifest.json) and [supplement](supplement/lake-manifest.json) manifests pin the dependencies, including Mathlib and TauCeti.

```sh
git clone --branch v0.1.0 https://github.com/Saigyukari/ordinary-lieb-dominance.git
cd ordinary-lieb-dominance/lean
lake exe cache get
lake build
lake env lean Audit.lean
cd ../supplement
lake build
lake env lean Audit.lean
```

For optional kernel replay and a separate Nanoda check of the listed targets and dependencies, run `bash verify.sh --replay --external` in `supplement/` on Linux with the pinned toolchain.

## Internal milestones

- **December 11, 2026, 16:19:36 PST** (December 12, 00:19:36 UTC). The internal run reported that all remaining checks for orders 311–5,380 passed. The December 11 draft *An all-order argument for ordinary permanental dominance* gave a candidate all-order argument conditional on earlier reductions and estimates.
- **December 12, 2026, 14:14:31 UTC**. The earliest successful all-order Codex audit result we located includes `OrdinaryLieb.ordinaryDominance` and `OrdinaryLieb.lieb`. The explicit irreducible formulation was added afterward.
- **December 12, 2026, 14:20:32 UTC**. The clean build and audit finished with `OrdinaryLieb.lieb_irreducible` and the three axioms above. Codex recorded the result at 14:20:44 UTC. These times come from local run records. The release audit reproduced the same core audit output.

We used the time before publication to organize the argument and make the proof and certificates readable and reproducible.

## Optional historical replay

The [finite certificate archive](https://github.com/Saigyukari/ordinary-lieb-dominance/releases/download/v0.1.0/certificates-311-5380.zip) contains the original numerical inputs, tables and replay programs for the remaining interval. The ledger checks coverage. The full run regenerates all 81 grid rows. Both take the earlier shape reductions, endpoint switches, Gram estimate and cycle bounds as inputs. See the [release notes](https://github.com/Saigyukari/ordinary-lieb-dominance/releases/tag/v0.1.0) for the dependency list.

Use 64-bit Linux, Python 3.10+ with assertions enabled, Bash, GNU C++17 with OpenMP, GMP development headers with 64-bit limbs, GNU coreutils, diffutils and unzip. From the download directory run

```sh
unzip certificates-311-5380.zip
cd certificates-311-5380
sha256sum -c SHA256SUMS
python3 -IB ledger.py
python3 -IB crosscheck.py
OMP_NUM_THREADS=6 bash replay.sh --full
```
