module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun

import Mathlib.Tactic

/-!
# Statements behind the governed Draft 1 paper (`SophieGermainBrun.PaperDraft1`)

This file is additive: it changes no declaration of the three modules imported by
`SophieGermainBrun`. It gathers, each in the form printed as one numbered statement of the
paper `papers/sophie-germain-primes-sieve/draft1`, the three statements the paper credits to
Lean:

* `paper_fixed_point`: the scaled floor and ceiling sums enclose the partial sum `S(N)` and
  differ by `π(N) - 1`, for every `N ≥ 2`;
* `paper_partial_sum`: from the two scaled sums at `10 ^ 14` (the hypotheses, supplied by the
  sieve), the count `π(10 ^ 14)`, the largest Sophie Germain prime up to `10 ^ 14` and a
  22-place enclosure of `S(10 ^ 14)`;
* `paper_assembly`: the final step from a tail bound `S - S(10 ^ 14) ≤ t` to bounds on `S`.

For Draft 1 the tail bound (the sieve inequality of Riesel and Vaughan and the numerical
integration) was proved in writing, with a certificate. It is now proved in Lean from the
atomic hypotheses of `SophieGermainBrun.Hypotheses` (the two scaled sums, Riesel–Vaughan /
Klyve's sieve inequality, and Platt–Trudgian's `F` for the stacked bound): see
`SophieGermainBrun.TailBoundsEndToEnd`, whose master theorems need neither a summability nor a
tail hypothesis.
-/

@[expose] public section

namespace SophieGermainBrun

/-- The scaled sums enclose the partial sum: for every `N ≥ 2`,
`⌊2^96/p⌋`-sums `≤ 2^96 S(N) ≤` `⌈2^96/p⌉`-sums, and the two sums differ by exactly
`π(N) - 1` (every term but `1/2` is inexact at scale `2^96`). -/
theorem paper_fixed_point (N : ℕ) (hN : 2 ≤ N) :
    (sumFloor (sgFinset N) : ℝ) / (W : ℝ) ≤ sgSumR N ∧
      sgSumR N ≤ (sumCeil (sgFinset N) : ℝ) / (W : ℝ) ∧
      sumCeil (sgFinset N) - sumFloor (sgFinset N) = sgCount N - 1 :=
  ⟨(sg_fixedPoint_enclosure N).1, (sg_fixedPoint_enclosure N).2,
    sumCeil_sub_sumFloor_sg hN⟩

/-- The partial sum at `10 ^ 14`, given the two scaled sums the sieve reports: the count is
`132822315652`, the largest Sophie Germain prime `p ≤ 10 ^ 14` is `99999999999821`, and
`1.4929175838939786984992 ≤ S(10 ^ 14) ≤ 1.4929175838939787001757`. -/
theorem paper_partial_sum
    (hSF : sumFloor (sgFinset (10 ^ 14)) = 118281116957155007512238473743)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = 118281116957155007645060789394) :
    sgCount (10 ^ 14) = 132822315652 ∧
      (Nat.Prime 99999999999821 ∧ Nat.Prime (2 * 99999999999821 + 1)) ∧
      (∀ n : ℕ, 99999999999821 < n → n ≤ 10 ^ 14 → ¬ IsSophieGermain n) ∧
      (14929175838939786984992 : ℝ) / 10 ^ 22 ≤ sgSumR (10 ^ 14) ∧
      sgSumR (10 ^ 14) ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 := by
  have hdiff := sumCeil_sub_sumFloor_sg (N := 10 ^ 14) (by norm_num)
  rw [hSF, hSC] at hdiff
  have hcount : sgCount (10 ^ 14) = 132822315652 := by
    have hpos : 1 ≤ sgCount (10 ^ 14) := by
      unfold sgCount
      exact Finset.card_pos.mpr ⟨2, two_mem_sgFinset (by norm_num)⟩
    omega
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hSF, hSC] at hfp
  have hdec := record14_decimal_enclosure
  unfold SF14 SC14 at hdec
  exact ⟨hcount, ⟨prime_99999999999821, prime_199999999999643⟩,
    largest_sg_le_10_pow_14, le_trans hdec.1 hfp.1, le_trans hfp.2 hdec.2⟩

/-- The final step: if the series converges, the scaled sums at `10 ^ 14` are those the
sieve reports and `S - S(10 ^ 14) ≤ t`, then
`1.4929175838939786984992 ≤ S ≤ 1.4929175838939787001757 + t`. -/
theorem paper_assembly
    (hsum : Summable sgTerm)
    (hSF : sumFloor (sgFinset (10 ^ 14)) = 118281116957155007512238473743)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = 118281116957155007645060789394)
    (t : ℝ) (htail : S21 - sgSumR (10 ^ 14) ≤ t) :
    (14929175838939786984992 : ℝ) / 10 ^ 22 ≤ S21 ∧
      S21 ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 + t := by
  obtain ⟨-, -, -, hlo, hhi⟩ := paper_partial_sum hSF hSC
  have hle : sgSumR (10 ^ 14) ≤ S21 := sgSumR_le_S21 hsum (10 ^ 14)
  refine ⟨le_trans hlo hle, ?_⟩
  calc S21 = sgSumR (10 ^ 14) + (S21 - sgSumR (10 ^ 14)) := by ring
    _ ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 + t := add_le_add hhi htail

end SophieGermainBrun
