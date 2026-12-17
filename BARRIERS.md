# External Hypothesis Barriers and Formalization Scope (`sophie-germain-primes-sieve`)

## Summary

All **3 of 3 main paper results** (`Theorem 1`, `Proposition 2`, `Proposition 3`), **4 of 4 abstract claims** (`Theorem 1`, `Proposition 2`, `Proposition 3`, `Lemma 6`), and all **9 of 9 compared theorems** (`Challenge.lean` / `Solution.lean` / `comparator.json`) are formalized and proved end-to-end in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`; `Solution.lean` and the audited `SophieGermainBrun` library contain zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` holds the 9 intentional Palomar Comparator `sorry` placeholders), with zero original proof work left outside the Lean kernel. Both the table below and the statement-fidelity ledger `SophieGermainBrun/fidelity.json` follow the companion paper's 9-statement shared numbering (Zenodo v3: 3 main results `Theorem 1`, `Proposition 2`, `Proposition 3`, tagged `is_main: true`, plus `Proposition 4` and `Lemmas 5–9` as supporting compared results) across the exact same 9 compared theorems in `comparator.json`.

### Mapping Against the Companion Paper (`https://mathdiscoveries.org/results/sophie-germain-primes-sieve`)

Every numbered theorem, proposition, and lemma in the companion paper is proved in pure-kernel Lean 4 in `SophieGermainBrun.Compared` (re-exported by `Solution.lean` and matched by `Challenge.lean` / `comparator.json`):

| Paper Statement (`id`) | Section & Role | Current Lean 4 Status | Compared Declaration (`SophieGermainBrunChallenge.*`) |
|---|---|---|---|
| **Theorem 1** (`thm_main`: `1.4929175 < S_{2,1} < 1.7784675`; `1.4929 < S_{2,1} < 1.7785`) | §1, Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`) | `enclosure_shift1` |
| **Proposition 2** (`prop_partial`: `pi_{2,1}(10^14) = 132,822,315,652`, largest SG prime `99,999,999,999,821`, 22-decimal `S(10^14)`) | §1, Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`) | `partial_sum_10_14` |
| **Proposition 3** (`prop_cond`: `1.4929175 < S_{2,1} < 1.7767303`; `1.4929 < S_{2,1} < 1.7768` under Hypothesis H) | §1, Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`, `PlattTrudgianHypH`) | `enclosure_stacked` |
| **Proposition 4** (`enclosure_landed`: `1.4929175 < S_{2,1} < 1.7848201`; `1.4929 < S_{2,1} < 1.7849`) | §1, Secondary (baseline) | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`) | `enclosure_landed` |
| **Lemma 5** (`lem_fixed`: `F_N/W <= S(N) <= C_N/W`, `C_N - F_N = pi_{2,1}(N) - 1`) | §3, Secondary | **Proved unconditionally in pure-kernel Lean 4** | `fixed_point_enclosure` |
| **Lemma 6** (`lem_abel_convergence`: convergence of `S_{2,1}`) | §3, Abstract + Secondary | **Proved in pure-kernel Lean 4** (given `KlyveSieveSegmentsHyp`); discrete Abel summation + grid steps proved in `TailBounds.lean` / `TailAnalytic.lean` | `summable_sgTerm` |
| **Lemma 7** (`tail_landed`: `S_{2,1} - S(10^14) <= 0.2919024432`) | §3, Secondary | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`) | `tail_landed` |
| **Lemma 8** (`lem_tail_unconditional`: `S_{2,1} - S(10^14) <= 0.2855498448`, Shift-1) | §3, Secondary | **Proved in pure-kernel Lean 4** via kernel-checked rational certificate (`TailCert*`, `TailDecide`) | `tail_shift1` |
| **Lemma 9** (`lem_tail_under_H`: `S_{2,1} - S(10^14) <= 0.2838126177`, conditional stacked under Hypothesis H) | §3, Secondary | **Proved in pure-kernel Lean 4** via kernel-checked rational certificate (`TailCert*`, `TailDecide`) | `tail_stacked` |

The standalone generic assembly helper (`SophieGermainBrun.paper_assembly`) is directly subsumed by the end-to-end compared theorems `enclosure_landed`, `enclosure_shift1`, and `enclosure_stacked`. The Lean proofs work directly from Riesel–Vaughan's raw `(L, B(L))` table with the `2 sqrt(y)` error kept explicit (`TailAnalytic.lean`, `TailCertSound.lean`), eliminating any dependence on Wagstaff's Table 5 absorbed constants `D(L)`.

## Irreducible External Barriers (3 Atomic External Hypotheses)

No custom `axiom` is declared. Instead, the three genuinely irreducible external inputs are isolated as explicit `Prop`-valued definitions in `Challenge.lean` (and matching structures in `SophieGermainBrun/Hypotheses.lean`):

1. **`SophieGermainBrunChallenge.CertifiedSieveSums14Hyp`** (`external_compute_scale`)
   - **What it assumes:** Only the two `2^96`-scaled integer accumulator totals at `10^14`: `sumFloor (sgFinset (10^14)) = SF14` (`118281116957155007512238473743`) and `sumCeil (sgFinset (10^14)) = SC14` (`118281116957155007645060789394`).
   - **Why it is irreducible in Lean 4:** Enumerating all `132,822,315,652` Sophie Germain primes `p <= 10^14` and accumulating 128-bit `2^96`-scaled reciprocals requires large-scale external C sieve computation (archived on the companion page `https://mathdiscoveries.org/results/sophie-germain-primes-sieve`, not shipped or re-executed inside this standalone Lean package), which is many orders of magnitude beyond Lean 4 kernel reduction scale.
   - **What is proved in-kernel (not smuggled):** `sgCount (10^14) = 132822315652` (derived from `SC14 - SF14 = sgCount (10^14) - 1`), Pratt primality of `99,999,999,999,821` and `199,999,999,999,643`, the 29-witness gap proof of maximality on `(99,999,999,999,821, 10^14]`, and the 22-decimal enclosure of `S(10^14)`.

2. **`SophieGermainBrunChallenge.KlyveSieveSegmentsHyp`** (`external_literature_not_in_mathlib`)
   - **What it assumes:** Riesel and Vaughan's published explicit large-sieve / Selberg-sieve interval inequality (Ark. Mat. 21 (1983), Lemma 5, eq. (3.20), 22-row table p. 54; restated in Wagstaff 2021, Theorem 2) for `(p, 2p + 1)` on `(M, M + y]` when `log y >= L`, with `c_2` conservatively rounded upward at the 20th decimal.
   - **Why it is irreducible here:** Explicit upper-bound Selberg/large-sieve machinery with optimized numerical weights (Riesel-Vaughan 1983, Sections 2-3) is a substantial published analytic number theory theorem not yet formalized in Mathlib.

3. **`SophieGermainBrunChallenge.PlattTrudgianHypH`** (`external_literature_not_in_mathlib`, conditional)
   - **What it assumes:** Hypothesis H — transferring Platt and Trudgian (2020; `arXiv:1803.01925`, Lemmas 1, 2, 4, Section 4.2) continuous denominator function `F(y)` (with outward-rounded constants `A_6 = 8.72606`, `A_7 = -8.13199`, `A_8 = 22267.55 >= 22267.5413` from Lemmas 1 & 4 rather than §4.2's inward-rounded `22267.54`, and `A_9 = 27.6336`) from twin primes `(p, p + 2)` on `[1, x]` to Sophie Germain primes `(p, 2p + 1)` on shifted intervals `(M, M + y]` for `log y >= 24`.
   - **Why it is irreducible here:** Both because Platt-Trudgian's Preissmann-constant sieve lemma is not in Mathlib and because the paper itself explicitly leaves Hypothesis H unproved as a conditional assumption restricted strictly to `tail_stacked` and `enclosure_stacked`.
