# `SophieGermainBrun` — Lean 4 Formalization of the Sophie Germain Brun Constant Tightening

Formalizes the mathematical structure, exact fixed-point rounding soundness, discrete Abel
summation, analytic tail-bound integrals, the Shift-1 interval improvement, and the three
`10^14` enclosures of the Sophie Germain Brun constant
$$S_{2,1} = \sum_{\substack{p\text{ prime} \\ 2p+1\text{ prime}}} \frac{1}{p}.$$

The three enclosures (landed `1.4929175 < S_{2,1} < 1.7848201`, Shift-1
`1.4929175 < S_{2,1} < 1.7784675`, stacked `1.4929175 < S_{2,1} < 1.7767303`) are proved end
to end in `TailBoundsEndToEnd.lean`. Their only arguments are atomic external hypotheses
(`Hypotheses.lean`): the two bulk-sieve sums at `10^14`, the Riesel–Vaughan (1983) interval sieve
inequality (restated for `(2, 1)` by Wagstaff 2021), and, for the stacked bound only, Platt–Trudgian's `F` in the same inequality.
Neither `Summable sgTerm` nor a tail bound `S_{2,1} - S(10^14) ≤ t` is assumed.

## Build & Verification

From the package root:

```bash
lake build                                       # SophieGermainBrun, Challenge, Solution
lake build SophieGermainBrun.Sanity SophieGermainBrun.PaperDraft1  # sanity & summary modules
lake env lean SophieGermainBrun/Verify.lean        # #print axioms on the library's 209 theorems
lake env lean SophieGermainBrun/VerifyDraft1.lean  # library + Sanity + PaperDraft1 (261)
python3 tools/gen_tail_cert.py -c shift -o SophieGermainBrun/TailCertShiftData.lean
python3 tools/gen_tail_cert.py -c stack -o SophieGermainBrun/TailCertStackData.lean
```

The generator is an exact `fractions.Fraction` mirror of the Lean checker `TailCert.lean`; the
two commands above reproduce the checked-in data files byte for byte. The kernel evaluates the
checks in `TailDecide.lean` (`decide +kernel`, about 100 s for the module).

`SophieGermainBrun/Verify.lean` runs `#print axioms` on all 209 explicitly listed library theorems
and lemmas (the nine compared statements of `Compared.lean` included, not public definitions,
structures, or instances), `Sanity.lean` holds 49 ground-truth, mutant, and hypothesis-satisfiability witnesses,
and `VerifyDraft1.lean` covers those 258 theorems plus the 3 of `PaperDraft1.lean`. Build and audit settings:
- Lean `v4.35.0` + Mathlib `v4.35.0`,
- `autoImplicit = false`, `relaxedAutoImplicit = false`,
- 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `unsafe`, 0 `implemented_by`, 0 `@[extern]`, 0 `native_decide`,
- 0 compiler warnings in the library (the only warnings of `lake build` are the nine `sorry`
  placeholders of `Challenge.lean`, the Palomar statement file; they are proved in
  `Compared.lean` and re-exported by `Solution.lean`),
- ONLY Lean's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture & Theorem Map

### 1. `SophieGermainBrun/Primes.lean` (60 theorems — 100% unconditional)

| Claim / Result | Lean Declaration | Summary |
|---|---|---|
| Safe prime ↔ Sophie Germain prime | `isSafePrime_iff` | `IsSafePrime (2 * p + 1) ↔ IsSophieGermain p` |
| Modular congruence (mod 3, mod 6) | `sg_mod_three`, `sg_mod_six` | For SG prime `p > 3`, `p % 3 = 2` and `p % 6 = 5` |
| Safe prime congruence (mod 12) | `safe_mod_twelve`, `isSafePrime_mod_twelve` | For SG `p > 3` (safe `q > 7`), `(2*p+1) % 12 = 11` |
| General odd-prime & mod-5 exclusion | `sg_general_mod`, `sg_mod_five_eq_two` | For odd prime `q`, `p % q = (q-1)/2 → 2*p+1 = q`; `p % 5 = 2 → p = 2` |
| Base-10 last-digit exclusion | `sg_mod_ten_ne_seven`, `sg_mod_ten` | No SG prime ends in `7`; for `p > 5`, `p % 10 ∈ {1, 3, 9}` |
| Löh (1989): Cunningham closed form | `cunningham_succ_eq` | `cunningham p k + 1 = 2 ^ k * (p + 1)` |
| Löh (1989): FLT termination | `cunningham_dvd_at_pred`, `cunningham_not_prime_at_pred`, `cunningham_chain_bounded`, `cunningham_chain_finite` | For odd prime `p`, `p ∣ cunningham p (p - 1)` and `¬ Nat.Prime (cunningham p (p - 1))`; every chain from prime `p` is finite (at most `p - 1` terms for odd `p`, and `cunningham 2 5 = 95` for `p = 2`) |
| Exact small-scale ground-truth checks (`N = 10, 100, 1000`) | `sgFinset_10`, `sgCount_10`, `sgFinset_100`, `sgCount_100`, `sgSumQ_100_enclosure`, `sgCount_1000` | Pure-kernel verified `sgFinset 100 = {2,3,5,11,23,29,41,53,83,89}`, `sgCount 100 = 10`, `1.26874575999 < sgSumQ 100 < 1.26874576000`, `sgCount 1000 = 37`, plus small non-examples `not_sg_7`, `not_sg_13` |
| Pure-kernel Pratt primality engine | `modPowAux_eq`, `modPowFuel_eq`, `modPow_eq`, `prime_of_pratt` | Verified binary modular exponentiation + `lucas_primality` Pratt certificate checker |
| `10^14` record threshold | `prime_99999999999821`, `prime_199999999999643`, `isSophieGermain_99999999999821`, `largest_sg_le_10_pow_14` | Unconditional Pratt proof that `p = 99,999,999,999,821` and `2p+1 = 199,999,999,999,643` are prime, PLUS 29-witness gap closure proving `99,999,999,999,821` is the exact largest SG prime `≤ 10^14` |

### 2. `SophieGermainBrun/FixedPoint.lean` (20 theorems — 100% unconditional)

| Claim / Result | Lean Declaration | Summary |
|---|---|---|
| Exact `2^96` fixed-point enclosure | `fixedPoint_enclosure`, `sg_fixedPoint_enclosure` | `sumFloor S / 2^96 ≤ ∑_{p ∈ S} 1/p ≤ sumCeil S / 2^96` |
| Termwise ceil-minus-floor law | `ceilTerm_sub_floorTerm`, `sg_dvd_W_iff` | `ceilTerm p = floorTerm p + if p ∣ 2^96 then 0 else 1`; among SG primes, `p ∣ 2^96 ↔ p = 2` |
| Exact ceil-minus-floor invariant (`SC - SF = count - 1`) | `sumCeil_eq_sumFloor_add_sg`, `sumCeil_sub_sumFloor_sg`, `enclosure_width_bound`, `enclosure_width_nat_bound` | For every `N ≥ 2`, `sumCeil (sgFinset N) - sumFloor (sgFinset N) = sgCount N - 1`, giving width `(sgCount N - 1) / 2^96` |
| Exact small-scale benchmark checks (`N = 10, 100`) | `sumFloor_sgFinset_10`, `sumCeil_sgFinset_10`, `sumFloor_sgFinset_100`, `sumCeil_sgFinset_100` | Bit-exact agreement with companion bulk-sieve benchmarks at `N = 10` and `N = 100` |
| `10^14` 22-decimal-place conversion | `record14_diff_eq`, `record14_decimal_enclosure`, `record14_width_lt` | `SC14 - SF14 = COUNT14 - 1 = 132,822,315,651`, `1.4929175838939786984992 ≤ SF14/2^96`, `SC14/2^96 ≤ 1.4929175838939787001757`, width `< 1.7 × 10^-18` |

### 3. `SophieGermainBrun/TailBounds.lean` (36 theorems — unconditional analytic machinery + explicitly parameterized `10^14` headlines)

| Claim / Result | Lean Declaration | Summary |
|---|---|---|
| Infinite Brun constant `S_{2,1}` convergence | `sgSumR_le_S21`, `sg_summable_of_bounded`, `S21_le_of_partial_bound` | Monotone partial-sum lower bound `sgSumR N ≤ S21` and convergence from any uniform upper bound |
| Discrete Abel summation (direct & Shift-1) | `abel_reciprocal_sum_identity`, `abel_shifted_reciprocal_sum_identity`, `sum_Ico_inv_sub_inv` | Exact finite summation-by-parts identities for `sgSumR Y - sgSumR X` |
| Shift-1 upper-sum & min-bound soundness (companion archive scripts) | `shift1_tail_le_of_pointwise_bound`, `shift1_monotone_grid_step`, `shift1_min_bound_sound`, `shift1_min_le_direct` | Exact soundness of replacing `π(k) - π(X)` by `min(B(k) - π(X), U(k - X + 1))` and constant-ceiling grid steps `G * (1/a - 1/b)` |
| Exact FTC integrals over `ℝ` | `integral_inv_sq`, `integral_inv_mul_log_sq`, `integral_klyve_segment`, `klyve_segment_le_tail`, `integral_two_sqrt_div_sq` | Exact antiderivatives for `1/t^2`, `1/(t (log t)^2)`, Klyve's `1/(t log t (D + log t))`, and Platt–Trudgian's `(2 √t)/t^2` (`4/√a - 4/√b`) |
| Monotonicity on `[8, ∞)` & sieve-to-`S_{2,1}` bridges | `two_lt_log_eight`, `div_log_mul_add_mono`, `klyve_discrete_sum_le_integral`, `abel_sum_le_integral_klyve`, `direct_log_tail_bound`, `sg_summable_of_sieve_bound`, `sgBrun_le_of_direct_bound`, `sgBrun_le_of_klyve_single_segment`, `sgBrun_le_of_klyve_segments`, `sgBrun_le_of_platt_trudgian_single_segment` | Unconditional summability and whole-sum upper bounds from Halberstam–Richert, single-segment and multi-segment Klyve Table-5 bounds, and Platt–Trudgian (`+ 2 √n` → `+ 4 / √X`) |
| Parameterized `10^14` enclosures (companion archive tail scripts) | `sophie_germain_enclosure_landed`, `sophie_germain_enclosure_pt_nonshifted`, `sophie_germain_enclosure_shift1`, `sophie_germain_enclosure_pt` | Explicitly parameterized proofs of `(1.4929, 1.7849)` (landed), `(1.4929, 1.7829)` (PT non-shifted), `(1.4929, 1.7785)` (Shift-1), and `(1.4929, 1.7768)` (stacked Shift-1 + PT), plus 7-place enclosures |
| Exact Wagstaff (2021) gap comparison | `gap_comparison_vs_wagstaff` | Exact arithmetic: stacked width `0.2839 < 0.2856 < 0.2920 < 0.3129` (Wagstaff 2021), relative cut `290 / 3129 > 9.268%` (rounded to `~10%` in summary headlines), and Wagstaff's gap is `> 10.2%` wider (`3129 / 2839 > 1.102`) |

### 4. The end-to-end layer (142 theorems)

| Module | Theorems | Content |
|---|---|---|
| `Hypotheses.lean` | 0 | The three atomic external hypotheses (`structure … : Prop`, no `axiom`): `CertifiedSieveSums14Hyp` (`sumFloor (sgFinset (10^14)) = SF14`, `sumCeil (sgFinset (10^14)) = SC14`), `KlyveSieveSegmentsHyp` (Riesel–Vaughan 1983, Lemma 5, eq. (3.20), p. 54, restated for `(a, b) = (2, 1)` in Wagstaff 2021, Theorem 2: for every row `(L, B(L))` of the 22-row Riesel–Vaughan table and every interval `(M, M + y]` with `log y ≥ L`, `π_{2,1}(M + y) - π_{2,1}(M) ≤ 16 c₂ y / (log y (B(L) + log y)) + 2 √y`; identifier retains historical name, while Klyve 2007 treated twin primes `(p, p + 2)`), `PlattTrudgianHypH` (the same inequality with Platt–Trudgian's `F(y)` in place of `B(L)`, for `log y ≥ 24`) |
| `TailCert.lean` | 0 | Computable certificate checker over `ℚ`/`ℕ`: rational `log` bounds, Abel pieces on `[10^14 + a, 10^14 + b)`, Riesel–Vaughan / Hypothesis H regions with a closed-form tail |
| `TailCertShiftData.lean`, `TailCertStackData.lean` | 0 | Certificate data from `tools/gen_tail_cert.py` (101 Shift-1 pieces; 1227 stacked pieces) |
| `TailAnalytic.lean` | 37 | Real analysis: rational log bounds, the tangent majorant of `y/(log y (B + log y))`, `2 √y ≤ y/r + r`, the Abel piece bound, the multi-segment closed-form tail, and `S21_sub_le_of_tail` (summability plus `S - S(X) ≤ pieces + tail - π(X)/T + 4/√T`) |
| `TailCertSound.lean` | 22 | Soundness: each check that returns `true` implies its real-number inequality |
| `TailDecide.lean` | 13 | `decide +kernel` evaluation: all checks pass, and the three rational values are at most `0.2919024432`, `0.2855498448`, `0.2838126177` |
| `TailBoundsEndToEnd.lean` | 12 | `sgCount_X0_of_sums` (`π_{2,1}(10^14) = 132822315652` from the two sums), `partial_sum_of_sums` (the count, the largest Sophie Germain prime up to `10^14` and the 22-place enclosure of `S(10^14)` from the two sums), `sgTerm_summable` (from `KlyveSieveSegmentsHyp` alone), `tail_landed`, `tail_shift1`, `tail_stacked`, and the master theorems `sophie_germain_enclosure_landed_e2e`, `sophie_germain_enclosure_shift1_e2e`, `sophie_germain_enclosure_stacked_e2e` |
| `Compared.lean` | 9 | The Palomar statements (namespace `SophieGermainBrunChallenge`): the definitions and statements of `../Challenge.lean`, verbatim, each proved from the theorems above |
| `Sanity.lean` | 49 | Hypothesis-satisfiability and definition tests: ground values and planted mutants of the library's counting definitions, `16 c₂`, the table shape, satisfiable antecedents of both sieve hypotheses and a shape mutant (15); an affirmative and a negative test of each of the 18 compared definitions of `Compared.lean` (unsound-direction roundings of `c₂` and the Platt–Trudgian constants, a perturbed first row as a mutant of Riesel–Vaughan p. 54's table) and the hypothesis-satisfiability witness of `fixed_point_enclosure` (34) |

Certified tail values (exact rational arithmetic, regenerated by the generator and checked by
the kernel) against their targets, the 10-place tail bounds in the companion paper (Section 3, Lemmas 7–9): landed `0.2918785382… ≤ 0.2919024432`, Shift-1 `0.2855248373… ≤ 0.2855498448`,
stacked `0.2838091197… ≤ 0.2838126177`. The enclosures carry the companion paper's strict lower bound
`1.4929175 < S_{2,1}`, from `1.4929175 < 1.4929175838939786984992 ≤ S(10^14) ≤ S_{2,1}`.

The Palomar files `../Challenge.lean`, `../Solution.lean` (a re-export of the library) and
`../comparator.json` expose nine statements, proved in `Compared.lean`: `fixed_point_enclosure`, `partial_sum_10_14`, `summable_sgTerm`, `tail_landed`,
`tail_shift1`, `tail_stacked`, `enclosure_landed`, `enclosure_shift1`, `enclosure_stacked`.

## Trust Boundary

1. **100% Unconditionally Proved in Lean 4 Kernel (no external assumptions):**
   - All Sophie Germain / safe prime modular laws (`Primes.lean`), Löh's Cunningham-chain finiteness theorem (`cunningham_chain_bounded`, `cunningham_chain_finite`), exact counts/sums to `100` and `1000` (`sgFinset_100`, `sgSumQ_100_enclosure`, `sgCount_1000 = 37`), Pratt primality of `99,999,999,999,821` and `199,999,999,999,643`, and the 29-witness gap proof `largest_sg_le_10_pow_14`.
   - Exact `2^96` fixed-point enclosure soundness (`fixedPoint_enclosure`, `sg_fixedPoint_enclosure`), the exact `SC - SF = π_{2,1}(N) - 1` invariant for all `N ≥ 2` (`sumCeil_sub_sumFloor_sg`), exact benchmark matches at `N = 10, 100`, and the 22-decimal-place arithmetic conversion `record14_decimal_enclosure`.
   - All discrete Abel summation identities, Shift-1 grid soundness theorems, FTC integrals (`integral_inv_sq`, `integral_inv_mul_log_sq`, `integral_klyve_segment`, `integral_two_sqrt_div_sq`), `[8, ∞)` monotonicity, and the general sieve-to-`S_{2,1}` convergence and multi-segment upper-bound theorems (`sgBrun_le_of_direct_bound`, `sgBrun_le_of_klyve_segments`, `sgBrun_le_of_platt_trudgian_single_segment`), plus `gap_comparison_vs_wagstaff`.
2. **Atomic external hypotheses (`Hypotheses.lean`, explicit arguments of the end-to-end theorems, never axioms):**
   - **`CertifiedSieveSums14Hyp`, the external `10^14` sieve totals:** `sumFloor (sgFinset (10 ^ 14)) = SF14` and `sumCeil (sgFinset (10 ^ 14)) = SC14`, supplied as an explicit external hypothesis from external `10^14` C sieve computations archived on the companion page (`https://mathdiscoveries.org/results/sophie-germain-primes-sieve`; the external sieve implementations and execution receipts are absent from this standalone Lean package, so those external totals cannot be independently verified from this record). The count `π_{2,1}(10^14) = 132822315652` is derived from them in Lean.
   - **`KlyveSieveSegmentsHyp`, the published sieve inequality:** Riesel–Vaughan (1983, Lemma 5, eq. (3.20), p. 54; restated by Wagstaff 2021, Theorem 2) for `(a, b) = (2, 1)`, with the 22-row Riesel–Vaughan table constants `B(L)` and the `2 √y` term kept explicit (Wagstaff's Table 5 `D(L)`, which absorbs that term, is not used; the Lean identifier retains the historical name, while Klyve 2007 treated twin primes `(p, p + 2)`). `c₂` is rounded up at the 20th decimal.
   - **`PlattTrudgianHypH`, the conditional input of the stacked bound only:** Platt–Trudgian (2020; `arXiv:1803.01925`) Lemma 2's `F` (constants rounded outward in the direction that lowers `F`: `A₆ = 8.72606`, `A₇ = -8.13199`, `A₈ = 22267.55 ≥ 22267.5413` from Lemmas 1 & 4 rather than §4.2's inward-rounded `22267.54`, `A₉ = 27.6336`) in the interval form (3.20) for `(2, 1)`. Platt and Trudgian state their lemma for `π₂(x)`; its carry to `(2, 1)` and to intervals is the companion paper's inference, which is why it is a separate hypothesis and the stacked enclosure is stated as conditional on it.
   - Because these three structures are external results, Lean cannot exhibit an inhabitant of any of them, so the eight compared statements that take them as binders have no `∃ binders, True` hypothesis-satisfiability witness in `Sanity.lean` (only `fixed_point_enclosure` has one). `Sanity.lean` instead shows that their side conditions are satisfiable and that the Platt–Trudgian form bounds a nonzero count.
   - The companion archive's numerical tail-integral scripts (`https://mathdiscoveries.org/results/sophie-germain-primes-sieve`) are no longer inputs: the kernel-checked certificate replaces them. The non-shifted Platt–Trudgian enclosure `sophie_germain_enclosure_pt_nonshifted` (`< 1.7828930`, from the non-shifted Platt–Trudgian tail bound `≤ 0.2899754`) and the original four `sophie_germain_enclosure_*` theorems of `TailBounds.lean` remain parameterized by `hsum`/`htail`: they keep their 7-place `htail` hypotheses (the end-to-end theorems pass them the 10-place certified tails) and now conclude the strict lower bound `1.4929175 < S_{2,1}`.
3. **Quantitative precision note on Wagstaff (2021) gap cut:**
   - Wagstaff (2021) Theorem 4 gives `1.4898 < S_{2,1} < 1.8027` (4-place width `0.3129`; 7-place `1.8026367 - 1.4898357 = 0.3128010`).
   - The stacked enclosure gives `1.4929 < S_{2,1} < 1.7768` (4-place width `0.2839`; 7-place `1.7767303 - 1.4929175 = 0.2838128`).
   - The exact relative gap reduction is `(0.3129 - 0.2839) / 0.3129 = 290 / 3129 ≈ 9.268%` (while Wagstaff's gap is `3129 / 2839 ≈ 1.1021×`, i.e., `> 10.2%` wider than the stacked gap). Both exact rational bounds are formalized in `gap_comparison_vs_wagstaff`.
