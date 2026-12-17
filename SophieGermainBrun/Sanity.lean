module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun

import Mathlib.Tactic

/-!
# Sanity receipts for the definitions and hypotheses of `SophieGermainBrun`

Named theorems only (no `example`), zero `sorry`, standard axioms only.

* `<def>_ground` / `<def>_mutant`: a ground-truth value of each counting definition and a
  planted wrong value it rejects.
* `*_antecedent_nonvacuous`: every row of the Riesel–Vaughan table, and the Platt–Trudgian
  threshold `log y ≥ 24`, applies to some interval length `y` (for Platt–Trudgian, an interval
  that contains a Sophie Germain prime), so neither hypothesis is vacuous through its side
  condition.
* `*_shape_mutant`: the hypotheses are not trivially strong: with the main term and the
  `2 √y` term deleted, the inequality is false (an interval of length `y ≥ e^24` from `0`
  contains the Sophie Germain prime `2`).

The end-to-end theorems of `TailBoundsEndToEnd` take only the three hypothesis structures as
binders; those are published theorems (or, for Platt–Trudgian, a conditional input) that Lean
cannot witness, so no `∃ binders, True` receipt is possible for them.
-/

@[expose] public section

namespace SophieGermainBrun

/-! ### Definitions: ground values and planted mutants -/

/-- `11` and `23` are prime. -/
theorem isSophieGermain_ground : IsSophieGermain 11 := isSG_11

/-- `7` is prime but `15` is not. -/
theorem isSophieGermain_mutant : ¬ IsSophieGermain 7 := not_sg_7

/-- `π_{2,1}(100) = 10`: `2, 3, 5, 11, 23, 29, 41, 53, 83, 89`. -/
theorem sgCount_ground : sgCount 100 = 10 := sgCount_100

/-- `π_{2,1}(100) ≠ 11`. -/
theorem sgCount_mutant : sgCount 100 ≠ 11 := by
  rw [sgCount_100]; decide

/-- `π_{2,1}(1000) = 37`. -/
theorem sgCount_ground_1000 : sgCount 1000 = 37 := sgCount_1000

/-- The fixed-point scale is `2^96 = 79228162514264337593543950336`. -/
theorem W_ground : W = 79228162514264337593543950336 := by
  unfold W; norm_num

/-- At `N = 10` (`2, 3, 5`) the scaled sums differ by `π_{2,1}(10) - 1 = 2`. -/
theorem sumCeil_sub_sumFloor_ground : sumCeil (sgFinset 10) - sumFloor (sgFinset 10) = 2 := by
  rw [sumCeil_sub_sumFloor_sg (by norm_num), sgCount_10]

open TailCert in
/-- `16 c₂` at the rounded constant: `10.56258905354991318288`. -/
theorem cRV_ground : cRV = 1056258905354991318288 / 10 ^ 20 := by
  decide +kernel

open TailCert in
/-- Riesel–Vaughan's table has 22 rows. -/
theorem rvRowsQ_length : rvRowsQ.length = 22 := by
  decide +kernel

open TailCert in
/-- The first row is `(24, 0.97)`. -/
theorem rvRowsQ_head : rvRowsQ.head? = some (24, 97 / 100) := by
  decide +kernel

/-- Platt–Trudgian's `F` is nonnegative. -/
theorem ptF_nonneg (x : ℝ) : 0 ≤ ptF x := le_max_left _ _

/-! ### Hypotheses: side conditions are satisfiable -/

open TailCert in
/-- Every row `(L, B)` applies to the interval length `⌈e^L⌉`. -/
theorem rvRows_antecedent_nonvacuous :
    ∀ L : ℕ, ∀ B : ℚ, (L, B) ∈ rvRowsQ → ∃ y : ℕ, (L : ℝ) ≤ Real.log y :=
  fun L _ _ => ⟨ceilExp L, le_log_ceilExp L⟩

/-- The interval `(0, ⌈e^24⌉]` contains a Sophie Germain prime (`2`, as `⌈e^24⌉ ≥ 2`). -/
theorem sgCount_ceilExp_24_pos : 1 ≤ sgCount (ceilExp 24) := by
  have h1 := ten_pow_ten_le_exp_24
  have h2 : Real.exp 24 ≤ (ceilExp 24 : ℝ) := Nat.le_ceil _
  have h3 : (2 : ℝ) ≤ (ceilExp 24 : ℝ) := by nlinarith
  exact sgCount_pos_of_ge_two (by exact_mod_cast h3)

/-- The Platt–Trudgian threshold `log y ≥ 24` holds for an interval `(M, M + y]` that contains a
Sophie Germain prime (`M = 0`, `y = ⌈e^24⌉`), so the hypothesis bounds a nonzero count. -/
theorem platt_trudgian_antecedent_nonvacuous :
    ∃ M y : ℕ, (24 : ℝ) ≤ Real.log y ∧ 1 ≤ sgCount (M + y) - sgCount M :=
  ⟨0, ceilExp 24, le_log_ceilExp 24, by
    rw [Nat.zero_add, sgCount_zero, Nat.sub_zero]
    exact sgCount_ceilExp_24_pos⟩

/-- With both terms deleted, the interval inequality is false at `M = 0`, `y = ⌈e^24⌉`. -/
theorem interval_shape_mutant :
    ¬ ∀ M y : ℕ, (24 : ℝ) ≤ Real.log y → (sgCount (M + y) : ℝ) - (sgCount M : ℝ) ≤ 0 := by
  intro h
  have h1 := h 0 (ceilExp 24) (le_log_ceilExp 24)
  have h2 : 1 ≤ sgCount (0 + ceilExp 24) := by
    rw [Nat.zero_add]; exact sgCount_ceilExp_24_pos
  rw [sgCount_zero] at h1
  have h3 : (1 : ℝ) ≤ (sgCount (0 + ceilExp 24) : ℝ) := by exact_mod_cast h2
  push_cast at h1
  linarith

end SophieGermainBrun

/-! ### The compared definitions: a ground value and a planted mutant of each

These test the constants `Challenge.lean` declares (namespace `SophieGermainBrunChallenge`, carried
by `Compared.lean`), so the kernel binding can tie every compared definition to an affirmative and
a negative theorem. The nine compared statements need hypothesis-satisfiability witnesses `∃ binders, True`: the
one for `fixed_point_enclosure` is below. The other eight take `CertifiedSieveSums14Hyp`,
`KlyveSieveSegmentsHyp` or `PlattTrudgianHypH` as binders; those are external results (a sieve
computation to `10^14` and published sieve inequalities) that Lean cannot prove, so no witness
of them is possible here. -/

namespace SophieGermainBrunChallenge

/-- The binder `2 ≤ N` of `fixed_point_enclosure` is satisfiable. -/
theorem fixed_point_enclosure_nonvacuous : ∃ (N : ℕ) (_ : 2 ≤ N), True :=
  ⟨2, le_rfl, trivial⟩

/-- `11` and `23` are prime. -/
theorem isSophieGermain_ground : IsSophieGermain 11 := SophieGermainBrun.isSG_11

/-- `7` is prime but `15` is not. -/
theorem isSophieGermain_mutant : ¬ IsSophieGermain 7 := SophieGermainBrun.not_sg_7

/-- The Sophie Germain primes up to `10` are `2, 3, 5`. -/
theorem sgFinset_ground : sgFinset 10 = {2, 3, 5} := SophieGermainBrun.sgFinset_10

/-- `7` is not among them. -/
theorem sgFinset_mutant : sgFinset 10 ≠ {2, 3, 5, 7} := by
  rw [sgFinset_ground]; decide

/-- `π_{2,1}(100) = 10`. -/
theorem sgCount_ground : sgCount 100 = 10 := SophieGermainBrun.sgCount_100

/-- `π_{2,1}(100) ≠ 11`. -/
theorem sgCount_mutant : sgCount 100 ≠ 11 := by
  rw [sgCount_ground]; decide

/-- `S(10) = 1/2 + 1/3 + 1/5`. -/
theorem sgSumR_ground : sgSumR 10 = 1 / 2 + 1 / 3 + 1 / 5 := by
  unfold sgSumR
  rw [sgFinset_ground]
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

/-- Adding `1/7` (`7` is not a Sophie Germain prime) changes the value. -/
theorem sgSumR_mutant : sgSumR 10 ≠ 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 := by
  rw [sgSumR_ground]; norm_num

/-- The term at the Sophie Germain prime `11` is `1/11`. -/
theorem sgTerm_ground : sgTerm 11 = 1 / 11 := by
  unfold sgTerm
  rw [ite_eq_left isSophieGermain_ground]
  norm_num

/-- The term at `7` is `0`, not `1/7`. -/
theorem sgTerm_mutant : sgTerm 7 ≠ 1 / 7 := by
  unfold sgTerm
  rw [ite_eq_right isSophieGermain_mutant]
  norm_num

/-- Every term is nonnegative, so `S ≥ 0`. -/
theorem S21_nonneg : 0 ≤ S21 := by
  unfold S21
  exact tsum_nonneg fun p => by
    unfold sgTerm
    split_ifs
    · positivity
    · exact le_rfl

/-- `S` is not negative. -/
theorem S21_mutant : S21 ≠ -1 := by
  intro h
  have := S21_nonneg
  linarith

/-- The fixed-point scale is `2^96 = 79228162514264337593543950336`. -/
theorem W_ground : W = 79228162514264337593543950336 := by
  norm_num [W]

/-- It is not `2^64`. -/
theorem W_mutant : W ≠ 2 ^ 64 := by
  norm_num [W]

/-- `⌊2^96 / 3⌋ = 26409387504754779197847983445`. -/
theorem sumFloor_ground : sumFloor {3} = 26409387504754779197847983445 := by
  norm_num [sumFloor, W]

/-- `⌈2^96 / 3⌉ = 26409387504754779197847983446`. -/
theorem sumCeil_ground : sumCeil {3} = 26409387504754779197847983446 := by
  norm_num [sumCeil, W]

/-- `3 ∤ 2^96`, so the floor and ceiling sums differ at `{3}`. -/
theorem sumFloor_sumCeil_mutant : sumFloor {3} ≠ sumCeil {3} := by
  rw [sumFloor_ground, sumCeil_ground]; norm_num

/-- The two scaled sums at `10^14` differ by `π_{2,1}(10^14) - 1 = 132822315651`. -/
theorem SC14_sub_SF14_ground : SC14 - SF14 = 132822315651 := by
  norm_num [SC14, SF14]

/-- The floor sum at `10^14` is not the ceiling sum. -/
theorem SF14_SC14_mutant : SF14 ≠ SC14 := by
  norm_num [SC14, SF14]

/-- `16 c₂ = 10.56258905354991318288`. -/
theorem cRV_ground : cRV = 1056258905354991318288 / 10 ^ 20 := by
  norm_num [cRV]

/-- `c₂` rounded down at the 20th decimal (an unsound direction) gives another constant. -/
theorem cRV_mutant : cRV ≠ 16 * (66016181584686957392 / 10 ^ 20) := by
  norm_num [cRV]

/-- Riesel–Vaughan's table has 22 rows, the first `(24, 0.97)`. -/
theorem rvRowsQ_ground : rvRowsQ.length = 22 ∧ rvRowsQ.head? = some (24, 97 / 100) := by
  decide +kernel

/-- The first row is not Table 5's `(24, 0.95)`, whose `D` absorbs the `2 √y` term. -/
theorem rvRowsQ_mutant : rvRowsQ.head? ≠ some (24, 95 / 100) := by
  decide +kernel

/-- `A₆ = 8.72606` (Platt and Trudgian: `A₆ > 8.72606`). -/
theorem ptA6_ground : ptA6 = 872606 / 100000 := rfl

/-- Rounding `A₆` up (which raises `F`) gives another constant. -/
theorem ptA6_mutant : ptA6 ≠ 872607 / 100000 := by
  norm_num [ptA6]

/-- `A₇ = -8.13199` (Platt and Trudgian: `A₇ > -8.13199`). -/
theorem ptA7_ground : ptA7 = -813199 / 100000 := rfl

/-- Rounding `A₇` up (which raises `F`) gives another constant. -/
theorem ptA7_mutant : ptA7 ≠ -813198 / 100000 := by
  norm_num [ptA7]

/-- `A₈ = 22267.55` (outward rounding of `16 C c(2/5) H(-2/5) ρ^(1/5) = 22267.54128… < 22267.5413`
from Platt and Trudgian Lemmas 1 & 4, rather than §4.2's inward-rounded `22267.54`). -/
theorem ptA8_ground : ptA8 = 2226755 / 100 := rfl

/-- Platt and Trudgian §4.2's inward-rounded `22267.54` (which raises `F`) gives another constant. -/
theorem ptA8_mutant : ptA8 ≠ 2226754 / 100 := by
  norm_num [ptA8]

/-- `A₉ = 27.6336` (Platt and Trudgian: `A₉ < 27.63359`). -/
theorem ptA9_ground : ptA9 = 276336 / 10000 := rfl

/-- Rounding `A₉` down past the printed bound (which raises `F`) gives another constant. -/
theorem ptA9_mutant : ptA9 ≠ 2763358 / 100000 := by
  norm_num [ptA9]

/-- `F ≥ 0` everywhere (the `max {0, …}`). -/
theorem ptF_nonneg (x : ℝ) : 0 ≤ ptF x := le_max_left _ _

/-- `F` never takes a negative value such as `-1`. -/
theorem ptF_mutant (x : ℝ) : ptF x ≠ -1 := by
  intro h
  have := ptF_nonneg x
  linarith

end SophieGermainBrunChallenge
