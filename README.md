# Bounds on the Sum of Reciprocals of Sophie Germain Primes from a Partial Sum to 10^14

Pure-kernel Lean 4 (`v4.35.0`, with Mathlib `v4.35.0`) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sophie-germain-primes-sieve
- **Repository:** https://github.com/mathdiscoveries/sophie-germain-primes-sieve
- **License:** Apache-2.0

## Scope and Coverage

This package formalizes the exact `2^96` fixed-point rounding enclosure for the partial reciprocal sum `S(N) = sum_{p <= N, p and 2p+1 prime} 1/p`, derives the exact count `pi_{2,1}(10^14) = 132,822,315,652`, kernel-verified Pratt primality and maximality of `99,999,999,999,821` up to `10^14`, and 22-decimal enclosure of `S(10^14)` from the two bulk-sieve totals at `10^14`, and proves series convergence, 10-decimal tail bounds, and strict enclosures of the Sophie Germain Brun constant `S_{2,1}` (`1.4929175 < S_{2,1} < 1.7784675`, and `< 1.7767303` under Hypothesis H) via kernel-checked rational Abel-summation certificates. `Solution.lean` and the audited `SophieGermainBrun` library contain `zero sorry`, `zero native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` holds the 9 intentional Palomar Comparator `sorry` placeholders (Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission).

- **Compared statements:** 9 of 9 compared at exact statement fidelity in pure-kernel Lean 4 + Mathlib (1 unconditional fixed-point enclosure lemma + 8 parameterized explicitly over up to three irreducible atomic external hypotheses: `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`, and conditional `PlattTrudgianHypH` for the stacked bound).
- **Library audit:** 209 explicitly listed declarations audited in `SophieGermainBrun/Verify.lean` (including all 9 compared statements in `SophieGermainBrun.Compared`) plus 49 ground-truth, mutant, and hypothesis-satisfiability witnesses in `SophieGermainBrun/Sanity.lean`.

### Compared Theorems (`comparator.json` / `Challenge.lean` / `Solution.lean`)

1. `SophieGermainBrunChallenge.fixed_point_enclosure` (Lemma 5, unconditional, exact)
2. `SophieGermainBrunChallenge.partial_sum_10_14` (Proposition 2, given `CertifiedSieveSums14Hyp`, exact)
3. `SophieGermainBrunChallenge.summable_sgTerm` (Lemma 6 convergence, given `KlyveSieveSegmentsHyp`, exact)
4. `SophieGermainBrunChallenge.tail_landed` (Lemma 7 landed tail `<= 0.2919024432`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp`, exact)
5. `SophieGermainBrunChallenge.tail_shift1` (Lemma 8 Shift-1 tail `<= 0.2855498448`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp`, exact)
6. `SophieGermainBrunChallenge.tail_stacked` (Lemma 9 conditional stacked tail `<= 0.2838126177`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp` + `PlattTrudgianHypH`, exact)
7. `SophieGermainBrunChallenge.enclosure_landed` (Proposition 4 landed-interval baseline enclosure `1.4929175 < S_{2,1} < 1.7848201`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp`, exact)
8. `SophieGermainBrunChallenge.enclosure_shift1` (Theorem 1 Shift-1 enclosure `1.4929175 < S_{2,1} < 1.7784675`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp`, exact)
9. `SophieGermainBrunChallenge.enclosure_stacked` (Proposition 3 conditional stacked enclosure `1.4929175 < S_{2,1} < 1.7767303`, given `CertifiedSieveSums14Hyp` + `KlyveSieveSegmentsHyp` + `PlattTrudgianHypH`, exact)

## External Hypothesis Trust Boundary

No custom `axiom` is declared anywhere. The three external inputs are explicit `Prop`-valued definitions passed as arguments to the theorems that rely on them (see `BARRIERS.md` and `SophieGermainBrun/Hypotheses.lean`):

1. `CertifiedSieveSums14Hyp` (`external_compute_scale`): the two `2^96`-scaled floor and ceiling accumulator sums over Sophie Germain primes `p <= 10^14` computed by an external exact-integer C sieve (archived on the companion page, not shipped inside this standalone Lean package).
2. `KlyveSieveSegmentsHyp` (`external_literature_not_in_mathlib`): Riesel and Vaughan's (1983, Lemma 5, eq. (3.20), table p. 54; restated in Wagstaff 2021, Theorem 2) interval sieve upper bound for `(p, 2p + 1)` across all 22 table rows.
3. `PlattTrudgianHypH` (`external_literature_not_in_mathlib`, conditional): Hypothesis H transferring Platt and Trudgian's (2020; `arXiv:1803.01925`, Lemmas 1, 2, 4) denominator function `F(y)` — with outward-rounded constants `A_6 = 8.72606`, `A_7 = -8.13199`, `A_8 = 22267.55 >= 22267.5413` (rather than §4.2's inward-rounded `22267.54`), and `A_9 = 27.6336` — to `(p, 2p + 1)` on intervals of length `y >= e^24` (used only in `tail_stacked` and `enclosure_stacked`).

## Build and Verification

```bash
lake exe cache get
lake build
lake build SophieGermainBrun.Sanity
lake env lean SophieGermainBrun/Verify.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

## Prior Work and Antecedents

- **Samuel S. Wagstaff Jr.**, *"Sum of reciprocals of Germain primes"* (`https://cs.uwaterloo.ca/journals/JIS/VOL24/Wagstaff/wag4.html`) — Journal of Integer Sequences 24 (2021), Article 21.9.5 (read in full). Establishes 1.4898 < S_{2,1} < 1.8027 from S(10^13) and Riesel-Vaughan's sieve inequality.
- **Hans Riesel and Robert C. Vaughan**, *"On sums of primes"* (`doi:10.1007/BF02384300`) — Arkiv för Matematik 21 (1983), 45-74. Lemma 5, inequality (3.20), and the 22-row table on p. 54 supply the published interval sieve hypothesis KlyveSieveSegmentsHyp.
- **David J. Platt and Timothy S. Trudgian**, *"Improved bounds on Brun's constant"* (`arXiv:1803.01925`) — In From Analysis to Visualization, Springer Proc. Math. Stat. 313 (2020), 395-406; arXiv:1803.01925 (read in full). Lemmas 1, 2, 4 and Section 4.2 supply the continuous denominator function F(x) and constants A6-A9 used in the conditional shifted-interval hypothesis PlattTrudgianHypH for the stacked bound (with A8 = 22267.55 >= 22267.5413 and A9 = 27.6336 rounded outward in the direction that lowers F).
- **Dominic Klyve**, *"Explicit bounds on twin primes and Brun's constant"* (`doi:10.1349/ddlp.153`) — Ph.D. thesis, Dartmouth College (2007; library record 2014). Background reference on explicit twin-prime bounds and Brun's constant using Riesel-Vaughan's sieve inequality.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
