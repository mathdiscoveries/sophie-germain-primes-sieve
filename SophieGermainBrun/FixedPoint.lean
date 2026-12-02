module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.Primes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic

/-!
# Exact `2 ^ 96` Fixed-Point Floor/Ceil Reciprocal Enclosure Soundness (`sg_sieve.c`)

Formalizes the exact integer fixed-point arithmetic used by `sg_sieve.c` (`W = 2 ^ 96`) to enclose
`S_{2,1}(N) = ∑_{p ≤ N, p SG} 1 / p` without floating-point error:

- `floorTerm p = 2^96 / p` and `ceilTerm p = (2^96 + p - 1) / p`,
- `fixedPoint_enclosure` and `sg_fixedPoint_enclosure`: exact sound bracket
  `sumFloor S / 2^96 ≤ ∑_{p ∈ S} 1/p ≤ sumCeil S / 2^96`,
- `ceilTerm_sub_floorTerm`: `ceilTerm p = floorTerm p + if p ∣ 2^96 then 0 else 1`,
- `sumCeil_sub_sumFloor_sg`: for every `N ≥ 2`, `sumCeil (sgFinset N) - sumFloor (sgFinset N) = sgCount N - 1`
  (the exact R2/R3/R5 invariant verified across every checkpoint of `results.tsv`),
- `enclosure_width_bound`: exact width formula `(sgCount N - 1) / 2^96`,
- Exact hand-case matches against `results.tsv` at `N = 10` and `N = 100`, plus the exact
  22-decimal-place rational enclosure for the `10^14` checkpoint integers `SF14` and `SC14`.
-/

@[expose] public section

namespace SophieGermainBrun

/-- Fixed-point scale `W = 2 ^ 96` used by `sg_sieve.c`. -/
def W : ℕ := 2 ^ 96

/-- Scaled floor reciprocal `⌊2 ^ 96 / p⌋`. -/
def floorTerm (p : ℕ) : ℕ := W / p

/-- Scaled ceiling reciprocal `⌈2 ^ 96 / p⌉ = (2 ^ 96 + p - 1) / p`. -/
def ceilTerm (p : ℕ) : ℕ := (W + p - 1) / p

/-- Total scaled floor sum over a finite set `S`. -/
def sumFloor (S : Finset ℕ) : ℕ := ∑ p ∈ S, floorTerm p

/-- Total scaled ceiling sum over a finite set `S`. -/
def sumCeil (S : Finset ℕ) : ℕ := ∑ p ∈ S, ceilTerm p

/-- Positivity of `W` as a real number. -/
theorem W_pos : (0 : ℝ) < (W : ℝ) := by
  unfold W
  positivity

/-- Integer floor inequality `⌊W / p⌋ * p ≤ W`. -/
theorem floorTerm_mul_le (p : ℕ) : floorTerm p * p ≤ W := by
  unfold floorTerm
  rw [Nat.mul_comm]
  exact Nat.mul_div_le W p

/-- Integer ceiling inequality `W ≤ ⌈W / p⌉ * p` for `p > 0`. -/
theorem le_ceilTerm_mul {p : ℕ} (hp : 0 < p) : W ≤ ceilTerm p * p := by
  unfold ceilTerm
  have hdm := Nat.div_add_mod (W + p - 1) p
  have hmod : (W + p - 1) % p < p := Nat.mod_lt (W + p - 1) hp
  rw [Nat.mul_comm] at hdm
  omega

/-- Termwise lower bound: `floorTerm p / W ≤ 1 / p` for `p > 0`. -/
theorem floorTerm_le_inv_mul {p : ℕ} (hp : 0 < p) :
    (floorTerm p : ℝ) / (W : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ W_pos hpR, one_mul]
  exact_mod_cast floorTerm_mul_le p

/-- Termwise upper bound: `1 / p ≤ ceilTerm p / W` for `p > 0`. -/
theorem inv_mul_le_ceilTerm {p : ℕ} (hp : 0 < p) :
    (1 : ℝ) / (p : ℝ) ≤ (ceilTerm p : ℝ) / (W : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ hpR W_pos, one_mul]
  exact_mod_cast le_ceilTerm_mul hp

/-- Exact `2 ^ 96` fixed-point enclosure for any finite set `S` of positive integers. -/
theorem fixedPoint_enclosure (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) :
    (sumFloor S : ℝ) / (W : ℝ) ≤ (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ (sumCeil S : ℝ) / (W : ℝ) := by
  unfold sumFloor sumCeil
  constructor
  · push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun p hp => floorTerm_le_inv_mul (hpos p hp))
  · push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun p hp => inv_mul_le_ceilTerm (hpos p hp))

/-- Specialization of `fixedPoint_enclosure` to `sgFinset N`. -/
theorem sg_fixedPoint_enclosure (N : ℕ) :
    (sumFloor (sgFinset N) : ℝ) / (W : ℝ) ≤ sgSumR N ∧
      sgSumR N ≤ (sumCeil (sgFinset N) : ℝ) / (W : ℝ) := by
  unfold sgSumR
  exact fixedPoint_enclosure (sgFinset N) (fun p hp => sg_pos (mem_sgFinset.mp hp).2)

/-- Exact termwise gap between `ceilTerm p` and `floorTerm p`: `0` if `p ∣ W`, else `1`. -/
theorem ceilTerm_sub_floorTerm {p : ℕ} (hp : 0 < p) :
    ceilTerm p = floorTerm p + if p ∣ W then 0 else 1 := by
  unfold ceilTerm floorTerm
  have hdm := Nat.div_add_mod W p
  have hmod : W % p < p := Nat.mod_lt W hp
  by_cases hdvd : p ∣ W
  · simp only [hdvd, ↓reduceIte, add_zero]
    have hrem : W % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hW : W + p - 1 = (p - 1) + p * (W / p) := by omega
    rw [hW, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  · simp only [hdvd, ↓reduceIte]
    have hrem : 0 < W % p := by
      rcases Nat.eq_zero_or_pos (W % p) with h0 | hpos
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hdvd
      · exact hpos
    have hW : W + p - 1 = (W % p - 1) + p * (W / p + 1) := by
      calc W + p - 1 = p * (W / p) + W % p + p - 1 := by omega
        _ = (W % p - 1) + p * (W / p + 1) := by ring_nf; omega
    rw [hW, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]

/-- Among Sophie Germain primes, only `p = 2` divides `W = 2 ^ 96`. -/
theorem sg_dvd_W_iff {p : ℕ} (h : IsSophieGermain p) : p ∣ W ↔ p = 2 := by
  constructor
  · intro hdvd
    have h2 : p ∣ 2 := h.1.dvd_of_dvd_pow hdvd
    exact (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).mp h2
  · rintro rfl
    unfold W
    exact dvd_pow_self 2 (by decide)

/-- Exact additive identity for `N ≥ 2`: `sumCeil (sgFinset N) = sumFloor (sgFinset N) + (sgCount N - 1)`. -/
theorem sumCeil_eq_sumFloor_add_sg {N : ℕ} (hN : 2 ≤ N) :
    sumCeil (sgFinset N) = sumFloor (sgFinset N) + (sgCount N - 1) := by
  unfold sumCeil sumFloor sgCount
  have hrew :
      ∑ p ∈ sgFinset N, ceilTerm p =
        ∑ p ∈ sgFinset N, (floorTerm p + if p = 2 then 0 else 1) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hsg : IsSophieGermain p := (mem_sgFinset.mp hp).2
    rw [ceilTerm_sub_floorTerm (sg_pos hsg)]
    simp only [sg_dvd_W_iff hsg]
  rw [hrew, Finset.sum_add_distrib]
  congr 1
  have h2mem : 2 ∈ sgFinset N := two_mem_sgFinset hN
  rw [← Finset.add_sum_erase _ _ h2mem]
  simp only [↓reduceIte, zero_add]
  have hones : ∑ p ∈ (sgFinset N).erase 2, (if p = 2 then 0 else 1) =
      ∑ _p ∈ (sgFinset N).erase 2, 1 := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    simp [hne]
  rw [hones, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem h2mem]

/-- Exact R2/R3/R5 invariant: for every `N ≥ 2`, `SC - SF = π_{2,1}(N) - 1`. -/
theorem sumCeil_sub_sumFloor_sg {N : ℕ} (hN : 2 ≤ N) :
    sumCeil (sgFinset N) - sumFloor (sgFinset N) = sgCount N - 1 := by
  rw [sumCeil_eq_sumFloor_add_sg hN]
  exact Nat.add_sub_cancel_left _ _

/-- Exact real enclosure width formula for `N ≥ 2`. -/
theorem enclosure_width_bound {N : ℕ} (hN : 2 ≤ N) :
    ((sumCeil (sgFinset N) : ℝ) - (sumFloor (sgFinset N) : ℝ)) / (W : ℝ) =
      ((sgCount N - 1 : ℕ) : ℝ) / (W : ℝ) := by
  have hEq := sumCeil_eq_sumFloor_add_sg hN
  have hR : (sumCeil (sgFinset N) : ℝ) = (sumFloor (sgFinset N) : ℝ) + ((sgCount N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hEq
  rw [hR, add_sub_cancel_left]

/-- Exact natural-subtraction enclosure width formula for `N ≥ 2`. -/
theorem enclosure_width_nat_bound {N : ℕ} (hN : 2 ≤ N) :
    ((sumCeil (sgFinset N) - sumFloor (sgFinset N) : ℕ) : ℝ) / (W : ℝ) =
      ((sgCount N - 1 : ℕ) : ℝ) / (W : ℝ) := by
  rw [sumCeil_sub_sumFloor_sg hN]

/-! ### Exact Matches to `t2-run/pull/out/results.tsv` -/

/-- Exact match to `results.tsv` row `x = 10` (`sum_floor`). -/
theorem sumFloor_sgFinset_10 :
    sumFloor (sgFinset 10) = 81869101264739815513328748680 := by
  unfold sumFloor
  rw [sgFinset_10]
  decide

/-- Exact match to `results.tsv` row `x = 10` (`sum_ceil`). -/
theorem sumCeil_sgFinset_10 :
    sumCeil (sgFinset 10) = 81869101264739815513328748682 := by
  unfold sumCeil
  rw [sgFinset_10]
  decide

/-- Exact match to `results.tsv` row `x = 100` (`sum_floor`). -/
theorem sumFloor_sgFinset_100 :
    sumFloor (sgFinset 100) = 100520395261825739275979125783 := by
  unfold sumFloor
  rw [sgFinset_100]
  decide

/-- Exact match to `results.tsv` row `x = 100` (`sum_ceil`). -/
theorem sumCeil_sgFinset_100 :
    sumCeil (sgFinset 100) = 100520395261825739275979125792 := by
  unfold sumCeil
  rw [sgFinset_100]
  decide

/-- Recorded `10^14` Sophie Germain prime count (`OEIS A092816`, `results.tsv`). -/
def COUNT14 : ℕ := 132822315652

/-- Recorded `10^14` `2^96`-scaled floor sum (`t2-run/pull/out/results.tsv`). -/
def SF14 : ℕ := 118281116957155007512238473743

/-- Recorded `10^14` `2^96`-scaled ceiling sum (`t2-run/pull/out/results.tsv`). -/
def SC14 : ℕ := 118281116957155007645060789394

/-- Exact R2/R3/R5 invariant check on the `10^14` checkpoint integers: `SC14 - SF14 = COUNT14 - 1`. -/
theorem record14_diff_eq : SC14 - SF14 = COUNT14 - 1 := by
  decide

/-- Exact 22-decimal-place outward enclosure of the `10^14` fixed-point fractions (`t2-1-reading.md` §2):
`1.4929175838939786984992 ≤ SF14 / 2^96` and `SC14 / 2^96 ≤ 1.4929175838939787001757`. -/
theorem record14_decimal_enclosure :
    (14929175838939786984992 : ℝ) / 10 ^ 22 ≤ (SF14 : ℝ) / (W : ℝ) ∧
      (SC14 : ℝ) / (W : ℝ) ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 := by
  unfold SF14 SC14 W
  constructor <;> norm_num

/-- The `10^14` fixed-point bracket has width strictly less than `1.7 × 10^(-18)`. -/
theorem record14_width_lt :
    ((SC14 : ℝ) - (SF14 : ℝ)) / (W : ℝ) < (17 : ℝ) / 10 ^ 19 := by
  unfold SF14 SC14 W
  norm_num

end SophieGermainBrun
