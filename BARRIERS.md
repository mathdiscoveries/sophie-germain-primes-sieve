# External Hypothesis Barriers and Max-Compared-Lean Audit (`sophie-germain-primes-sieve`)

## Summary

All **3 of 3 main results** (`thm_main`, `prop_partial`, `prop_cond`) and all **9 of 9 compared theorems** (`Challenge.lean` / `Solution.lean` / `comparator.json`) are formalized and proved end-to-end in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only), with zero original proof work left outside the Lean kernel.

### Mapping Against `papers/sophie-germain-primes-sieve/draft1/trust-boundary.json`

In the earlier Draft 1 manuscript (written before the end-to-end tail formalization was completed), `thm_main` and `prop_cond` were still `written` and `lem_tail` was `cert_only`. Every headline claim and tail bound from Draft 1 is now proved in pure-kernel Lean 4 in `SophieGermainBrun.Compared` (re-exported by `Solution.lean` and matched by `Challenge.lean` / `comparator.json`):

| Draft 1 Claim | Role | Current Lean 4 Status | Compared Declaration (`SophieGermainBrunChallenge.*`) |
|---|---|---|---|
| `thm_main` (`1.4929175 < S_{2,1} < 1.7784675`; `1.4929 < S_{2,1} < 1.7785`) | Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`) | `enclosure_shift1` |
| `prop_partial` (`pi_{2,1}(10^14) = 132,822,315,652`, largest SG prime `99,999,999,999,821`, 22-decimal `S(10^14)`) | Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`) | `partial_sum_10_14` |
| `prop_cond` (`S_{2,1} < 1.7767303`, `S_{2,1} < 1.7768` under Hypothesis H) | Main + Abstract | **Proved in pure-kernel Lean 4** (given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`, `PlattTrudgianHypH`) | `enclosure_stacked` |
| `lem_fixed` (`F_N/W <= S(N) <= C_N/W`, `C_N - F_N = pi_{2,1}(N) - 1`) | Secondary | **Proved unconditionally in pure-kernel Lean 4** | `fixed_point_enclosure` |
| `lem_abel` (series convergence + partial summation) | Secondary | **Convergence proved in pure-kernel Lean 4** (given `KlyveSieveSegmentsHyp`); discrete Abel summation + grid steps proved in `TailBounds.lean` / `TailAnalytic.lean` | `summable_sgTerm` (plus library theorems in `TailBounds.lean`, `TailAnalytic.lean`) |
| `lem_tail` (`<= 0.2855498448` Shift-1; `<= 0.2838126177` under Hypothesis H) | Secondary | **Proved in pure-kernel Lean 4** via kernel-checked rational certificates (`TailCert*`, `TailDecide`) | `tail_shift1`, `tail_stacked` (plus `tail_landed` and `enclosure_landed` for Section 4 bound (a)) |
| `lem_assembly` (generic `t` assembly) | Secondary | **Proved in pure-kernel Lean 4** (`SophieGermainBrun.paper_assembly` in `PaperDraft1.lean`) and directly subsumed by `enclosure_landed`, `enclosure_shift1`, `enclosure_stacked` | Subsumed by `enclosure_*`; preserved in `PaperDraft1.lean` |
| `lem_absorb` (absorbing `2 sqrt(x)` into Wagstaff Table 5 `D(L)`) | Secondary scaffolding | **Bypassed (strictly stronger Lean route):** Lean works directly from Riesel-Vaughan's raw `(L, B(L))` table with explicit `2 sqrt(y)` via in-kernel tangent majorant and `4 / sqrt(T)` analytic bounds (`TailAnalytic.lean`, `TailCertSound.lean`), eliminating any dependence on Wagstaff's Table 5 constants `D(L)`. | Not needed by the end-to-end proofs |

## Irreducible External Barriers (3 Atomic External Hypotheses)

No custom `axiom` is declared. Instead, the three genuinely irreducible external inputs are isolated as explicit `Prop`-valued definitions in `Challenge.lean` (and matching structures in `SophieGermainBrun/Hypotheses.lean`):

1. **`SophieGermainBrunChallenge.CertifiedSieveSums14Hyp`** (`external_compute_scale`)
   - **What it assumes:** Only the two `2^96`-scaled integer accumulator totals at `10^14`: `sumFloor (sgFinset (10^14)) = SF14` (`118281116957155007512238473743`) and `sumCeil (sgFinset (10^14)) = SC14` (`118281116957155007645060789394`).
   - **Why it is irreducible in Lean 4:** Enumerating all `132,822,315,652` Sophie Germain primes `p <= 10^14` and accumulating 128-bit `2^96`-scaled reciprocals took `6,168.4 s` on 32 vCPUs in C (`sieve_a.c`) and `21,405.5 s` in an independent cross-check (`sieve_b.c`), which is many orders of magnitude beyond Lean 4 kernel reduction scale.
   - **What is proved in-kernel (not smuggled):** `sgCount (10^14) = 132822315652` (derived from `SC14 - SF14 = sgCount (10^14) - 1`), Pratt primality of `99,999,999,999,821` and `199,999,999,999,643`, the 29-witness gap proof of maximality on `(99,999,999,999,821, 10^14]`, and the 22-decimal enclosure of `S(10^14)`.

2. **`SophieGermainBrunChallenge.KlyveSieveSegmentsHyp`** (`external_literature_not_in_mathlib`)
   - **What it assumes:** Riesel and Vaughan's published explicit large-sieve / Selberg-sieve interval inequality (Ark. Mat. 21 (1983), Lemma 5, eq. (3.20), 22-row table p. 54; restated in Wagstaff 2021, Theorem 2) for `(p, 2p + 1)` on `(M, M + y]` when `log y >= L`, with `c_2` conservatively rounded upward at the 20th decimal.
   - **Why it is irreducible here:** Explicit upper-bound Selberg/large-sieve machinery with optimized numerical weights (Riesel-Vaughan 1983, Sections 2-3) is a substantial published analytic number theory theorem not yet formalized in Mathlib.

3. **`SophieGermainBrunChallenge.PlattTrudgianHypH`** (`external_literature_not_in_mathlib`, conditional)
   - **What it assumes:** Hypothesis H — transferring Platt and Trudgian's (2018, Lemmas 1, 2, 4, Section 4.2) continuous denominator function `F(y)` (with outward-rounded constants `A_6 = 8.72606`, `A_7 = -8.13199`, `A_8 = 22267.55 >= 22267.5413` from Lemmas 1 & 4 rather than §4.2's inward-rounded `22267.54`, and `A_9 = 27.6336`) from twin primes `(p, p + 2)` on `[1, x]` to Sophie Germain primes `(p, 2p + 1)` on shifted intervals `(M, M + y]` for `log y >= 24`.
   - **Why it is irreducible here:** Both because Platt-Trudgian's Preissmann-constant sieve lemma is not in Mathlib and because the paper itself explicitly leaves Hypothesis H unproved as a conditional assumption restricted strictly to `tail_stacked` and `enclosure_stacked`.
