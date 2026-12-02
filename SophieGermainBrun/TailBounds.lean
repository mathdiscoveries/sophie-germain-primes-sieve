module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.FixedPoint
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

/-!
# Abel Summation, Exact Analytic Tail Integrals, Shift-1 Improvement, and `S_{2,1}` Enclosures

Formalizes the analytic tail-bound machinery underlying Wagstaff (2021), Klyve (2007),
Platt–Trudgian (2018), and the Sophie Germain pod's `t2_tail.py`, `t3_shift.py`, `t3_pt.py`,
and `t3_stack.py`:

1. Infinite Sophie Germain Brun constant `S21 = ∑' p, if IsSophieGermain p then 1 / p else 0`,
   monotonicity `sgSumR_le_S21`, and summability from uniform partial-sum bounds
   (`sg_summable_of_bounded`, `S21_le_of_partial_bound`).
2. Exact discrete Abel summation identities (`abel_reciprocal_sum_identity`,
   `abel_shifted_reciprocal_sum_identity`) and Shift-1 grid upper-sum soundness
   (`shift1_tail_le_of_pointwise_bound`, `shift1_monotone_grid_step`, `shift1_min_bound_sound`).
3. Exact FTC interval integrals over `ℝ`:
   - `integral_inv_sq`: `∫_a^b dt / t^2 = 1 / a - 1 / b`,
   - `integral_inv_mul_log_sq`: `∫_a^b dt / (t (log t)^2) = 1 / log a - 1 / log b`,
   - `integral_klyve_segment`: `∫_a^b dt / (t log t (D + log t)) = (1/D) log((log b (log a + D))/(log a (log b + D)))`,
   - `integral_two_sqrt_div_sq`: `∫_a^b (2 √t / t^2) dt = 4 / √a - 4 / √b`.
4. Monotonicity of `t ↦ t / (log t (D + log t))` for `t ≥ 8 > e^2`, yielding unconditional
   summability and whole-sum bounds from Halberstam–Richert, single-segment and multi-segment
   Klyve Table-5 bounds, and Platt–Trudgian (`+ 2 √t`) bounds:
   - `direct_log_tail_bound`, `sg_summable_of_sieve_bound`, `sgBrun_le_of_direct_bound`,
   - `sgBrun_le_of_klyve_single_segment`, `sgBrun_le_of_klyve_segments`,
   - `sgBrun_le_of_platt_trudgian_single_segment`.
5. Explicitly parameterized headline `10^14` enclosures (`sophie_germain_enclosure_landed`,
   `sophie_germain_enclosure_pt_nonshifted`, `sophie_germain_enclosure_shift1`,
   `sophie_germain_enclosure_pt`) and exact gap comparison against Wagstaff (2021)
   (`gap_comparison_vs_wagstaff`).
-/

@[expose] public section

namespace SophieGermainBrun

/-! ### 1. Infinite Brun Constant `S_{2,1}` and Partial-Sum Convergence -/

/-- The `p`-th term of the Sophie Germain reciprocal series: `1 / p` if `p` is Sophie Germain,
else `0`. -/
noncomputable def sgTerm (p : ℕ) : ℝ :=
  if IsSophieGermain p then (1 : ℝ) / (p : ℝ) else 0

/-- The Sophie Germain Brun constant `S_{2,1} = ∑' p, if IsSophieGermain p then 1 / p else 0`. -/
noncomputable def S21 : ℝ :=
  ∑' p : ℕ, sgTerm p

/-- Every term of the Sophie Germain reciprocal series is nonnegative. -/
theorem sgTerm_nonneg (p : ℕ) : 0 ≤ sgTerm p := by
  unfold sgTerm
  split_ifs
  · positivity
  · exact le_rfl

/-- `sgSumR N` equals the sum of `sgTerm p` over `p ∈ Finset.range (N + 1)`. -/
theorem sgSumR_eq_sum_range (N : ℕ) :
    sgSumR N = ∑ p ∈ Finset.range (N + 1), sgTerm p := by
  unfold sgSumR sgTerm
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_sgFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hle, hsg⟩
    exact ⟨Nat.lt_succ_of_le hle, hsg⟩
  · rintro ⟨hlt, hsg⟩
    exact ⟨Nat.lt_succ_iff.mp hlt, hsg⟩

/-- `sgSumR` is monotone non-decreasing. -/
theorem sgSumR_mono {M N : ℕ} (h : M ≤ N) : sgSumR M ≤ sgSumR N := by
  unfold sgSumR
  refine Finset.sum_le_sum_of_subset_of_nonneg (sgFinset_mono h) ?_
  intro p _ _
  positivity

/-- Whenever `sgTerm` is summable, every finite partial sum `sgSumR N` is a lower bound on `S21`. -/
theorem sgSumR_le_S21 (hsum : Summable sgTerm) (N : ℕ) : sgSumR N ≤ S21 := by
  rw [sgSumR_eq_sum_range, S21]
  exact hsum.sum_le_tsum (Finset.range (N + 1)) (fun p _ => sgTerm_nonneg p)

/-- Any uniform upper bound on `sgSumR Y` for all `Y ≥ X` implies summability of `sgTerm`. -/
theorem sg_summable_of_bounded (X : ℕ) (U : ℝ) (hU : ∀ Y, X ≤ Y → sgSumR Y ≤ U) :
    Summable sgTerm := by
  refine summable_of_sum_range_le (c := U) sgTerm_nonneg ?_
  intro n
  have h1 : ∑ i ∈ Finset.range n, sgTerm i ≤ ∑ i ∈ Finset.range (max n X + 1), sgTerm i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sgTerm_nonneg i)
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  rw [← sgSumR_eq_sum_range] at h1
  exact le_trans h1 (hU (max n X) (le_max_right n X))

/-- If `sgTerm` is summable and `sgSumR Y ≤ U` for all `Y ≥ X`, then `S21 ≤ U`. -/
theorem S21_le_of_partial_bound (hsum : Summable sgTerm) (X : ℕ) (U : ℝ)
    (hU : ∀ Y, X ≤ Y → sgSumR Y ≤ U) : S21 ≤ U := by
  have htend : Filter.Tendsto (fun n => ∑ p ∈ Finset.range (n + 1), sgTerm p)
      Filter.atTop (nhds S21) :=
    (hsum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have htend' : Filter.Tendsto sgSumR Filter.atTop (nhds S21) :=
    htend.congr (fun n => (sgSumR_eq_sum_range n).symm)
  exact le_of_tendsto htend' (Filter.eventually_atTop.mpr ⟨X, hU⟩)

/-! ### 2. Exact Discrete Abel Summation & Shift-1 Soundness -/

/-- Difference of partial sums expressed via `sgCount` increments. -/
theorem sgSumR_sub_eq_sum (X Y : ℕ) (hXY : X ≤ Y) :
    sgSumR Y - sgSumR X =
      ∑ k ∈ Finset.Ico X Y, ((sgCount (k + 1) : ℝ) - (sgCount k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  induction Y, hXY using Nat.le_induction with
  | base => simp
  | succ m hXm ih =>
    rw [Finset.sum_Ico_succ_top hXm, ← ih, sgSumR_succ, sgCount_succ]
    split_ifs <;> push_cast <;> ring

/-- Exact discrete Abel summation identity (direct form) for `X ≤ Y`:
`S(Y) - S(X) = π(Y)/Y - π(X)/X + ∑_{k=X}^{Y-1} π(k) * (1/k - 1/(k+1))`. -/
theorem abel_reciprocal_sum_identity {X Y : ℕ} (hXY : X ≤ Y) :
    sgSumR Y - sgSumR X =
      (sgCount Y : ℝ) / (Y : ℝ) - (sgCount X : ℝ) / (X : ℝ) +
        ∑ k ∈ Finset.Ico X Y,
          (sgCount k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  induction Y, hXY using Nat.le_induction with
  | base => simp
  | succ m hXm ih =>
    rw [Finset.sum_Ico_succ_top hXm]
    have hstep : sgSumR (m + 1) - sgSumR m =
        ((sgCount (m + 1) : ℝ) - (sgCount m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
      rw [sgSumR_succ, sgCount_succ]
      split_ifs <;> push_cast <;> ring
    have hdiff : sgSumR (m + 1) - sgSumR X = (sgSumR m - sgSumR X) + (sgSumR (m + 1) - sgSumR m) := by
      ring
    rw [hdiff, ih, hstep]
    ring

/-- Exact discrete Abel summation identity (Shift-1 form) for `X ≤ Y`:
`S(Y) - S(X) = (π(Y) - π(X))/Y + ∑_{k=X}^{Y-1} (π(k) - π(X)) * (1/k - 1/(k+1))`. -/
theorem abel_shifted_reciprocal_sum_identity {X Y : ℕ} (hXY : X ≤ Y) :
    sgSumR Y - sgSumR X =
      ((sgCount Y : ℝ) - (sgCount X : ℝ)) / (Y : ℝ) +
        ∑ k ∈ Finset.Ico X Y,
          ((sgCount k : ℝ) - (sgCount X : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  induction Y, hXY using Nat.le_induction with
  | base => simp
  | succ m hXm ih =>
    rw [Finset.sum_Ico_succ_top hXm]
    have hstep : sgSumR (m + 1) - sgSumR m =
        ((sgCount (m + 1) : ℝ) - (sgCount m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
      rw [sgSumR_succ, sgCount_succ]
      split_ifs <;> push_cast <;> ring
    have hdiff : sgSumR (m + 1) - sgSumR X = (sgSumR m - sgSumR X) + (sgSumR (m + 1) - sgSumR m) := by
      ring
    rw [hdiff, ih, hstep]
    ring

/-- Telescoping sum of reciprocal step weights: `∑_{k=a}^{b-1} (1/k - 1/(k+1)) = 1/a - 1/b`. -/
theorem sum_Ico_inv_sub_inv {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.sum_Ico_succ_top ham, ih]
    ring

/-- Nonnegativity of each discrete Abel weight `1 / k - 1 / (k + 1)` for `1 ≤ k`. -/
theorem inv_sub_inv_succ_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [sub_nonneg]
  refine one_div_le_one_div_of_le hkpos ?_
  exact_mod_cast Nat.le_succ k

/-- Pointwise Shift-1 upper bound: replacing `π(k) - π(X)` by any pointwise upper bound `g k`. -/
theorem shift1_tail_le_of_pointwise_bound {X Y : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y) (g : ℕ → ℝ)
    (hg : ∀ k, X ≤ k → k < Y → (sgCount k : ℝ) - (sgCount X : ℝ) ≤ g k) :
    sgSumR Y - sgSumR X ≤
      ((sgCount Y : ℝ) - (sgCount X : ℝ)) / (Y : ℝ) +
        ∑ k ∈ Finset.Ico X Y, g k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  rw [abel_shifted_reciprocal_sum_identity hXY]
  gcongr with k hk
  · have hXk : X ≤ k := (Finset.mem_Ico.mp hk).1
    exact inv_sub_inv_succ_nonneg (le_trans hX hXk)
  · exact hg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2

/-- Soundness of one upper-sum grid piece `[a, b)` in `t3_shift.py` / `t3_stack.py`:
if `π(k) - π(X) ≤ G` on `[a, b)`, then the Abel contribution over `[a, b)` is at most
`G * (1 / a - 1 / b)`. -/
theorem shift1_monotone_grid_step {X a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (G : ℝ)
    (hG : ∀ k, a ≤ k → k < b → (sgCount k : ℝ) - (sgCount X : ℝ) ≤ G) :
    ∑ k ∈ Finset.Ico a b,
        ((sgCount k : ℝ) - (sgCount X : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      G * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
  calc
    ∑ k ∈ Finset.Ico a b,
        ((sgCount k : ℝ) - (sgCount X : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.Ico a b, G * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
          have hkb : k < b := (Finset.mem_Ico.mp hk).2
          exact mul_le_mul_of_nonneg_right (hG k hak hkb)
            (inv_sub_inv_succ_nonneg (le_trans ha hak))
    _ = G * ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
    _ = G * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
          rw [sum_Ico_inv_sub_inv hab]

/-- Shift-1 combined minimum bound: if `π(k) ≤ B` (landed sieve bound) and
`π(k) - π(X) ≤ U` (interval sieve bound on `(X, k]`), then `π(k) - π(X) ≤ min (B - π(X)) U`. -/
theorem shift1_min_bound_sound {X k : ℕ} {B U : ℝ}
    (hB : (sgCount k : ℝ) ≤ B)
    (hU : (sgCount k : ℝ) - (sgCount X : ℝ) ≤ U) :
    (sgCount k : ℝ) - (sgCount X : ℝ) ≤ min (B - (sgCount X : ℝ)) U :=
  le_min (by linarith) hU

/-- The Shift-1 minimum bound never exceeds the landed bound `B - π(X)`. -/
theorem shift1_min_le_direct (B piX U : ℝ) : min (B - piX) U ≤ B - piX :=
  min_le_left _ _

/-! ### 3. Exact FTC Interval Integrals over `ℝ` -/

/-- Exact FTC integral: `∫_a^b dt / t^2 = 1 / a - 1 / b` for `0 < a ≤ b`. -/
theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t ^ 2 = 1 / a - 1 / b := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -x⁻¹) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
    have h := (hasDerivAt_inv ht0).neg
    convert h using 1
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_div]
  ring

/-- Exact FTC integral: `∫_a^b dt / (t * (log t)^2) = 1 / log a - 1 / log b` for `1 < a ≤ b`. -/
theorem integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t * (Real.log t) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.log x)⁻¹) ((1 : ℝ) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht1)
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    have h1 : HasDerivAt (fun x : ℝ => (Real.log x)⁻¹)
        (-(Real.log t ^ 2)⁻¹ * t⁻¹) t :=
      (hasDerivAt_inv hlog0).comp t (Real.hasDerivAt_log ht0)
    convert h1.neg using 1
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine continuousOn_id.mul ?_
      refine (Real.continuousOn_log.mono ?_).pow 2
      intro t ht
      exact ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ha ht.1))
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
      exact mul_ne_zero (ne_of_gt (lt_trans zero_lt_one ht1))
        (pow_ne_zero 2 (ne_of_gt (Real.log_pos ht1)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_div]
  ring

/-- Exact FTC integral for one Klyve / Wagstaff Table-5 / Platt–Trudgian segment (`t2_tail.py`):
`∫_a^b dt / (t * log t * (D + log t)) = (1/D) * log((log b * (log a + D)) / (log a * (log b + D)))`. -/
theorem integral_klyve_segment {a b D : ℝ} (ha : 1 < a) (hab : a ≤ b) (hD : 0 < D) :
    ∫ t in a..b, (1 : ℝ) / (t * Real.log t * (D + Real.log t)) =
      (1 / D) * Real.log ((Real.log b * (Real.log a + D)) / (Real.log a * (Real.log b + D))) := by
  let F : ℝ → ℝ := fun x => (1 / D) * (Real.log (Real.log x) - Real.log (D + Real.log x))
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((1 : ℝ) / (t * Real.log t * (D + Real.log t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht1)
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hlog0 : Real.log t ≠ 0 := ne_of_gt hlog_pos
    have hDlog0 : D + Real.log t ≠ 0 := ne_of_gt (add_pos hD hlog_pos)
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hd1 : HasDerivAt (fun x => Real.log (Real.log x)) ((Real.log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log hlog0).comp t (Real.hasDerivAt_log ht0)
    have hd2 : HasDerivAt (fun x => Real.log (D + Real.log x)) ((D + Real.log t)⁻¹ * t⁻¹) t := by
      have hadd : HasDerivAt (fun x => D + Real.log x) t⁻¹ t :=
        (Real.hasDerivAt_log ht0).const_add D
      exact (Real.hasDerivAt_log hDlog0).comp t hadd
    have hd : HasDerivAt F ((1 / D) * ((Real.log t)⁻¹ * t⁻¹ - (D + Real.log t)⁻¹ * t⁻¹)) t :=
      (hd1.sub hd2).const_mul (1 / D)
    convert hd using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t * (D + Real.log t)))
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlogC : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ha ht.1)))
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.mul hlogC).mul (continuousOn_const.add hlogC)) ?_
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have hlp : 0 < Real.log t := Real.log_pos ht1
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (lt_trans zero_lt_one ht1)) (ne_of_gt hlp))
      (ne_of_gt (add_pos hD hlp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos (lt_of_lt_of_le ha hab)
  have hlaD : 0 < Real.log a + D := add_pos hla hD
  have hlbD : 0 < Real.log b + D := add_pos hlb hD
  dsimp only [F]
  rw [← mul_sub]
  congr 1
  rw [Real.log_div (mul_ne_zero (ne_of_gt hlb) (ne_of_gt hlaD))
      (mul_ne_zero (ne_of_gt hla) (ne_of_gt hlbD)),
    Real.log_mul (ne_of_gt hlb) (ne_of_gt hlaD),
    Real.log_mul (ne_of_gt hla) (ne_of_gt hlbD),
    add_comm D (Real.log b), add_comm D (Real.log a)]
  ring

/-- Tail dominance for one Klyve segment: dropping the finite upper endpoint `b` only increases
the integral to `(1 / D) * log ((log a + D) / log a)`. -/
theorem klyve_segment_le_tail {a b D : ℝ} (ha : 1 < a) (hab : a ≤ b) (hD : 0 < D) :
    (1 / D) * Real.log ((Real.log b * (Real.log a + D)) / (Real.log a * (Real.log b + D))) ≤
      (1 / D) * Real.log ((Real.log a + D) / Real.log a) := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos (lt_of_lt_of_le ha hab)
  have hlaD : 0 < Real.log a + D := add_pos hla hD
  have hlbD : 0 < Real.log b + D := add_pos hlb hD
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ (mul_pos hla hlbD) hla]
  have hpos : 0 < D * Real.log a * (Real.log a + D) := by positivity
  nlinarith

/-- Exact FTC integral for the `+ 2 √t` short-interval term in Riesel–Vaughan / Platt–Trudgian
(`t3_pt.py`, `t3_stack.py`): `∫_a^b (2 √t / t^2) dt = 4 / √a - 4 / √b`. -/
theorem integral_two_sqrt_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (2 * Real.sqrt t) / t ^ 2 = 4 / Real.sqrt a - 4 / Real.sqrt b := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -4 * x ^ (-(1 / 2 : ℝ))) ((2 * Real.sqrt t) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := ne_of_gt htpos
    have h1 := (Real.hasDerivAt_rpow_const (p := (-(1 / 2 : ℝ))) (x := t) (Or.inl ht0)).const_mul (-4 : ℝ)
    convert h1 using 1
    have hpow : t ^ (-(1 / 2 : ℝ) - 1) = Real.sqrt t / t ^ 2 := by
      rw [Real.sqrt_eq_rpow]
      have hdiv : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (1 / 2 : ℝ) / t ^ (2 : ℝ) := by norm_cast
      rw [hdiv, ← Real.rpow_sub htpos]
      norm_num
    rw [hpow]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (2 * Real.sqrt t) / t ^ 2)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      (continuousOn_pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha_pow : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt ha), Real.sqrt_eq_rpow]
  have hb_pow : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le ha hab)), Real.sqrt_eq_rpow]
  rw [ha_pow, hb_pow]
  simp only [div_eq_mul_inv]
  ring

/-! ### 4. Monotonicity on `[8, ∞)` and Analytic Sieve Tail Bounds -/

/-- `2 < log 8` (since `e^2 < 2.72^2 < 8`). -/
theorem two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 8)]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- For every `D ≥ 0`, the sieve density function `t ↦ t / (log t * (D + log t))` is
monotone non-decreasing on `[8, ∞)`. -/
theorem div_log_mul_add_mono {D : ℝ} (hD : 0 ≤ D) :
    MonotoneOn (fun t : ℝ => t / (Real.log t * (D + Real.log t))) (Set.Ici (8 : ℝ)) := by
  let f : ℝ → ℝ := fun t => t / (Real.log t * (D + Real.log t))
  have hderiv : ∀ t ∈ Set.Ici (8 : ℝ),
      HasDerivAt f
        ((D * (Real.log t - 1) + Real.log t * (Real.log t - 2)) /
          (Real.log t * (D + Real.log t)) ^ 2) t := by
    intro t ht
    have ht8 : (8 : ℝ) ≤ t := ht
    have ht1 : (1 : ℝ) < t := by linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog2 : (2 : ℝ) < Real.log t :=
      lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) ht8)
    have hlog_pos : 0 < Real.log t := by linarith
    have hDlog_pos : 0 < D + Real.log t := by linarith
    have hden_ne : Real.log t * (D + Real.log t) ≠ 0 := ne_of_gt (mul_pos hlog_pos hDlog_pos)
    have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hd_add : HasDerivAt (fun x => D + Real.log x) t⁻¹ t :=
      hd_log.const_add D
    have hd_den : HasDerivAt (fun x => Real.log x * (D + Real.log x))
        (t⁻¹ * (D + Real.log t) + Real.log t * t⁻¹) t :=
      hd_log.mul hd_add
    have hd_f : HasDerivAt f
        ((1 * (Real.log t * (D + Real.log t)) - t * (t⁻¹ * (D + Real.log t) + Real.log t * t⁻¹)) /
          (Real.log t * (D + Real.log t)) ^ 2) t :=
      (hasDerivAt_id t).div hd_den hden_ne
    convert hd_f using 1
    field_simp
    ring
  have hcont : ContinuousOn f (Set.Ici (8 : ℝ)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici (8 : ℝ)) hcont ?_ ?_
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht8 : (8 : ℝ) ≤ t := interior_subset ht
    have hlog2 : (2 : ℝ) < Real.log t :=
      lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) ht8)
    rw [(hderiv t ht8).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    nlinarith

/-- Discrete-to-integral comparison for the Klyve integrand itself on `[X, Y]` (`8 ≤ X ≤ Y`). -/
theorem klyve_discrete_sum_le_integral {X Y : ℕ} {C D : ℝ}
    (hX : 8 ≤ X) (hXY : X ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∑ k ∈ Finset.Ico X Y,
        (C * (k : ℝ) / (Real.log (k : ℝ) * (D + Real.log (k : ℝ)))) *
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) := by
  have hint_fn : ∀ a b : ℝ, (8 : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => C / (t * Real.log t * (D + Real.log t)))
        MeasureTheory.volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlogC : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.mul hlogC).mul (continuousOn_const.add hlogC)) ?_
    intro t ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have hlp : 0 < Real.log t := Real.log_pos ht1
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith [ht.1])) (ne_of_gt hlp))
      (ne_of_gt (by linarith))
  induction Y, hXY using Nat.le_induction with
  | base => simp
  | succ m hXm ih =>
    rw [Finset.sum_Ico_succ_top hXm]
    have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hX hXm
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hsplit : ∫ t in (X : ℝ)..((m + 1 : ℕ) : ℝ), C / (t * Real.log t * (D + Real.log t)) =
        (∫ t in (X : ℝ)..(m : ℝ), C / (t * Real.log t * (D + Real.log t))) +
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), C / (t * Real.log t * (D + Real.log t)) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hint_fn (X : ℝ) (m : ℝ) (by exact_mod_cast hX) (by exact_mod_cast hXm)
      · exact hint_fn (m : ℝ) ((m + 1 : ℕ) : ℝ) hm8 (by exact_mod_cast Nat.le_succ m)
    rw [hsplit]
    refine add_le_add ih ?_
    have hstep_int :
        (C * (m : ℝ) / (Real.log (m : ℝ) * (D + Real.log (m : ℝ)))) *
          (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            (C * (m : ℝ) / (Real.log (m : ℝ) * (D + Real.log (m : ℝ)))) / t ^ 2 := by
      rw [← integral_inv_sq hmpos (by exact_mod_cast Nat.le_succ m),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      ring
    rw [hstep_int]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m) ?_
      (hint_fn (m : ℝ) ((m + 1 : ℕ) : ℝ) hm8 (by exact_mod_cast Nat.le_succ m)) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)]
      refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (by linarith [ht.1]))
    · intro t ht
      have ht_ge : (m : ℝ) ≤ t := ht.1
      have htpos : 0 < t := lt_of_lt_of_le hmpos ht_ge
      have hmono := div_log_mul_add_mono hD hm8 (le_trans hm8 ht_ge) ht_ge
      have hle_num :
          C * (m : ℝ) / (Real.log (m : ℝ) * (D + Real.log (m : ℝ))) ≤
            C * (t / (Real.log t * (D + Real.log t))) := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hmono hC
      refine le_trans (div_le_div_of_nonneg_right hle_num (sq_nonneg t)) ?_
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hDlog_pos : 0 < D + Real.log t := by linarith
      have ht0 : t ≠ 0 := ne_of_gt htpos
      have hlog0 : Real.log t ≠ 0 := ne_of_gt hlog_pos
      have hDlog0 : D + Real.log t ≠ 0 := ne_of_gt hDlog_pos
      exact le_of_eq (by field_simp)

/-- Comparison of the discrete Abel sum against the exact Klyve integral on `[X, Y]` for any
`8 ≤ X ≤ Y`, `C ≥ 0`, `D ≥ 0`. -/
theorem abel_sum_le_integral_klyve {X Y : ℕ} {C D : ℝ}
    (hX : 8 ≤ X) (hXY : X ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : ∀ k, X ≤ k → k < Y →
      (sgCount k : ℝ) ≤ C * (k : ℝ) / (Real.log (k : ℝ) * (D + Real.log (k : ℝ)))) :
    ∑ k ∈ Finset.Ico X Y, (sgCount k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) := by
  refine le_trans ?_ (klyve_discrete_sum_le_integral hX hXY hC hD)
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hXk : X ≤ k := (Finset.mem_Ico.mp hk).1
  have hkY : k < Y := (Finset.mem_Ico.mp hk).2
  exact mul_le_mul_of_nonneg_right (hbound k hXk hkY)
    (inv_sub_inv_succ_nonneg (le_trans (by decide : 1 ≤ 8) (le_trans hX hXk)))

/-- Direct Halberstam–Richert / Brun finite tail bound: for any `8 ≤ X ≤ Y` and `C ≥ 0`, if
`π_{2,1}(n) ≤ C * n / (log n)^2` for all `n ≥ X`, then
`S(Y) ≤ S(X) - π(X)/X + C / log X`. -/
theorem direct_log_tail_bound {X Y : ℕ} {C : ℝ}
    (hX : 8 ≤ X) (hXY : X ≤ Y) (hC : 0 ≤ C)
    (hbound : ∀ n, X ≤ n → (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    sgSumR Y ≤ sgSumR X - (sgCount X : ℝ) / (X : ℝ) + C / Real.log (X : ℝ) := by
  have habel := abel_reciprocal_sum_identity hXY
  have hsum_le :
      ∑ k ∈ Finset.Ico X Y, (sgCount k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
        ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (0 + Real.log t)) := by
    refine abel_sum_le_integral_klyve hX hXY hC le_rfl ?_
    intro k hXk _
    simpa [zero_add, sq] using hbound k hXk
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hint_eq :
      ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (0 + Real.log t)) =
        C * (1 / Real.log (X : ℝ) - 1 / Real.log (Y : ℝ)) := by
    have hcongr :
        ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (0 + Real.log t)) =
          ∫ t in (X : ℝ)..(Y : ℝ), C * (1 / (t * (Real.log t) ^ 2)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_mul_log_sq hX1 (by exact_mod_cast hXY)]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY8 : (8 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast le_trans hX hXY
  have hlogY : (2 : ℝ) < Real.log (Y : ℝ) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) hY8)
  have hpiY : (sgCount Y : ℝ) / (Y : ℝ) ≤ C / (Real.log (Y : ℝ)) ^ 2 := by
    have h1 := hbound Y hXY
    rw [div_le_iff₀ hYpos]
    calc (sgCount Y : ℝ)
        ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := h1
      _ = C / (Real.log (Y : ℝ)) ^ 2 * (Y : ℝ) := by ring
  have hneg : C / (Real.log (Y : ℝ)) ^ 2 - C / Real.log (Y : ℝ) ≤ 0 := by
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hsq_pos : 0 < (Real.log (Y : ℝ)) ^ 2 := by positivity
    have heq : C / (Real.log (Y : ℝ)) ^ 2 - C / Real.log (Y : ℝ) =
        -(C * (Real.log (Y : ℝ) - 1)) / (Real.log (Y : ℝ)) ^ 2 := by
      field_simp
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hsq_pos)
  rw [hint_eq] at hsum_le
  have h1 : sgSumR Y - sgSumR X ≤
      C / (Real.log (Y : ℝ)) ^ 2 - (sgCount X : ℝ) / (X : ℝ) +
        C * (1 / Real.log (X : ℝ) - 1 / Real.log (Y : ℝ)) := by
    linarith
  have h2 : C * (1 / Real.log (X : ℝ) - 1 / Real.log (Y : ℝ)) =
      C / Real.log (X : ℝ) - C / Real.log (Y : ℝ) := by ring
  linarith

/-- Unconditional summability of `S_{2,1}` from any Halberstam–Richert sieve bound
`π_{2,1}(n) ≤ C * n / (log n)^2` (`n ≥ X ≥ 8`). -/
theorem sg_summable_of_sieve_bound {X : ℕ} {C : ℝ} (hX : 8 ≤ X) (hC : 0 ≤ C)
    (hbound : ∀ n, X ≤ n → (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    Summable sgTerm :=
  sg_summable_of_bounded X (sgSumR X - (sgCount X : ℝ) / (X : ℝ) + C / Real.log (X : ℝ))
    (fun _ hXY => direct_log_tail_bound hX hXY hC hbound)

/-- Whole-sum ceiling from a Halberstam–Richert sieve bound (`Wagstaff 2021` Theorem 1):
`S_{2,1} ≤ S(X) - π(X)/X + C / log X`. -/
theorem sgBrun_le_of_direct_bound {X : ℕ} {C : ℝ} (hX : 8 ≤ X) (hC : 0 ≤ C)
    (hbound : ∀ n, X ≤ n → (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    S21 ≤ sgSumR X - (sgCount X : ℝ) / (X : ℝ) + C / Real.log (X : ℝ) :=
  S21_le_of_partial_bound (sg_summable_of_sieve_bound hX hC hbound) X _
    (fun _ hXY => direct_log_tail_bound hX hXY hC hbound)

/-- Whole-sum ceiling for a single Klyve / Riesel–Vaughan segment (`D > 0`):
if `π_{2,1}(n) ≤ C * n / (log n * (D + log n))` for all `n ≥ X ≥ 8`, then
`S_{2,1}` converges and `S_{2,1} ≤ S(X) - π(X)/X + (C / D) * log ((log X + D) / log X)`. -/
theorem sgBrun_le_of_klyve_single_segment {X : ℕ} {C D : ℝ}
    (hX : 8 ≤ X) (hC : 0 ≤ C) (hD : 0 < D)
    (hbound : ∀ n, X ≤ n →
      (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ) * (D + Real.log (n : ℝ)))) :
    Summable sgTerm ∧
      S21 ≤ sgSumR X - (sgCount X : ℝ) / (X : ℝ) +
        (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) := by
  have hdirect : ∀ n, X ≤ n → (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    intro n hXn
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hX hXn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    refine le_trans (hbound n hXn) ?_
    rw [sq]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hlog_pos hlog_pos)
      (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hlog_pos))
  have hsum : Summable sgTerm := sg_summable_of_sieve_bound hX hC hdirect
  refine ⟨hsum, ?_⟩
  have htend_sg : Filter.Tendsto sgSumR Filter.atTop (nhds S21) := by
    have h1 : Filter.Tendsto (fun n => ∑ p ∈ Finset.range (n + 1), sgTerm p)
        Filter.atTop (nhds S21) :=
      (hsum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.congr (fun n => (sgSumR_eq_sum_range n).symm)
  set U := sgSumR X - (sgCount X : ℝ) / (X : ℝ) +
      (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ))
  have htend_err : Filter.Tendsto (fun Y : ℕ => U + C / (Real.log (Y : ℝ)) ^ 2)
      Filter.atTop (nhds (U + 0)) := by
    refine Filter.Tendsto.const_add U ?_
    have hlog_top : Filter.Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsq_top : Filter.Tendsto (fun Y : ℕ => (Real.log (Y : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_mul_atTop₀ hlog_top hlog_top).congr (fun Y => (sq (Real.log (Y : ℝ))).symm)
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul C (tendsto_inv_atTop_zero.comp hsq_top)
  rw [add_zero] at htend_err
  refine le_of_tendsto_of_tendsto htend_sg htend_err ?_
  refine Filter.eventually_atTop.mpr ⟨X, fun Y hXY => ?_⟩
  have habel := abel_reciprocal_sum_identity hXY
  have hsum_le := abel_sum_le_integral_klyve hX hXY hC (le_of_lt hD)
    (fun k hXk _ => hbound k hXk)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hint_eq :
      ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) =
        C * ((1 / D) * Real.log ((Real.log (Y : ℝ) * (Real.log (X : ℝ) + D)) /
          (Real.log (X : ℝ) * (Real.log (Y : ℝ) + D)))) := by
    have hcongr :
        ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) =
          ∫ t in (X : ℝ)..(Y : ℝ), C * (1 / (t * Real.log t * (D + Real.log t))) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_klyve_segment hX1 (by exact_mod_cast hXY) hD]
  have htail := klyve_segment_le_tail hX1 (Nat.cast_le.mpr hXY : (X : ℝ) ≤ (Y : ℝ)) hD
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hpiY : (sgCount Y : ℝ) / (Y : ℝ) ≤ C / (Real.log (Y : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hYpos]
    calc (sgCount Y : ℝ)
        ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := hdirect Y hXY
      _ = C / (Real.log (Y : ℝ)) ^ 2 * (Y : ℝ) := by ring
  have hmul_tail :
      C * ((1 / D) * Real.log ((Real.log (Y : ℝ) * (Real.log (X : ℝ) + D)) /
        (Real.log (X : ℝ) * (Real.log (Y : ℝ) + D)))) ≤
        (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_left htail hC
    calc _ ≤ C * ((1 / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ))) := hle
      _ = (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) := by ring
  rw [hint_eq] at hsum_le
  linarith

/-- Telescoping sum over `Fin m`: `∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0`. -/
theorem fin_sum_sub_telescope :
    ∀ {m : ℕ} (g : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (fun j : Fin (m + 1) => g j.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Multi-segment Klyve / Wagstaff Table-5 theorem (`t2_tail.py` general form):
for cutpoints `8 ≤ a 0 ≤ a 1 ≤ … ≤ a m` and positive `D 0, …, D m`, if `π_{2,1}(n)` obeys the
Klyve bound with `D i` on `[a i, a (i + 1))` and `D m` on `[a m, ∞)`, then `S_{2,1}` is bounded
above by `S(a 0) - π(a 0) / a 0` plus the exact sum of the `m` finite segment integrals and the
final infinite tail integral. -/
theorem sgBrun_le_of_klyve_segments {m : ℕ} (a : Fin (m + 1) → ℕ) (D : Fin (m + 1) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (ha0 : 8 ≤ a 0)
    (ha_mono : ∀ i : Fin m, a i.castSucc ≤ a i.succ)
    (hD_pos : ∀ i : Fin (m + 1), 0 < D i)
    (hseg : ∀ i : Fin m, ∀ n, a i.castSucc ≤ n → n < a i.succ →
      (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ) * (D i.castSucc + Real.log (n : ℝ))))
    (htail : ∀ n, a (Fin.last m) ≤ n →
      (sgCount n : ℝ) ≤ C * (n : ℝ) / (Real.log (n : ℝ) * (D (Fin.last m) + Real.log (n : ℝ)))) :
    Summable sgTerm ∧
      S21 ≤ sgSumR (a 0) - (sgCount (a 0) : ℝ) / ((a 0 : ℕ) : ℝ) +
        (∑ i : Fin m,
          (C / D i.castSucc) *
            Real.log ((Real.log (a i.succ : ℝ) * (Real.log (a i.castSucc : ℝ) + D i.castSucc)) /
              (Real.log (a i.castSucc : ℝ) * (Real.log (a i.succ : ℝ) + D i.castSucc)))) +
        (C / D (Fin.last m)) *
          Real.log ((Real.log (a (Fin.last m) : ℝ) + D (Fin.last m)) /
            Real.log (a (Fin.last m) : ℝ)) := by
  have ha_ge8 : ∀ i : Fin (m + 1), 8 ≤ a i := by
    intro i
    induction i using Fin.induction with
    | zero => exact ha0
    | succ j ih => exact le_trans ih (ha_mono j)
  have htail_res := sgBrun_le_of_klyve_single_segment (ha_ge8 (Fin.last m)) hC
    (hD_pos (Fin.last m)) htail
  refine ⟨htail_res.1, ?_⟩
  have htel :
      (sgSumR (a (Fin.last m)) - (sgCount (a (Fin.last m)) : ℝ) / ((a (Fin.last m) : ℕ) : ℝ)) -
        (sgSumR (a 0) - (sgCount (a 0) : ℝ) / ((a 0 : ℕ) : ℝ)) ≤
        ∑ i : Fin m,
          (C / D i.castSucc) *
            Real.log ((Real.log (a i.succ : ℝ) * (Real.log (a i.castSucc : ℝ) + D i.castSucc)) /
              (Real.log (a i.castSucc : ℝ) * (Real.log (a i.succ : ℝ) + D i.castSucc))) := by
    let g : Fin (m + 1) → ℝ := fun j => sgSumR (a j) - (sgCount (a j) : ℝ) / ((a j : ℕ) : ℝ)
    change g (Fin.last m) - g 0 ≤ _
    rw [← fin_sum_sub_telescope g]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h8i : 8 ≤ a i.castSucc := ha_ge8 i.castSucc
    have h1i : (1 : ℝ) < (a i.castSucc : ℝ) := by exact_mod_cast (by omega : 1 < a i.castSucc)
    have habel := abel_reciprocal_sum_identity (ha_mono i)
    have hsum_le := abel_sum_le_integral_klyve h8i (ha_mono i) hC (le_of_lt (hD_pos i.castSucc))
      (hseg i)
    have hint_eq :
        ∫ t in (a i.castSucc : ℝ)..(a i.succ : ℝ),
            C / (t * Real.log t * (D i.castSucc + Real.log t)) =
          (C / D i.castSucc) *
            Real.log ((Real.log (a i.succ : ℝ) * (Real.log (a i.castSucc : ℝ) + D i.castSucc)) /
              (Real.log (a i.castSucc : ℝ) * (Real.log (a i.succ : ℝ) + D i.castSucc))) := by
      have hcongr :
          ∫ t in (a i.castSucc : ℝ)..(a i.succ : ℝ),
              C / (t * Real.log t * (D i.castSucc + Real.log t)) =
            ∫ t in (a i.castSucc : ℝ)..(a i.succ : ℝ),
              C * (1 / (t * Real.log t * (D i.castSucc + Real.log t))) := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_klyve_segment h1i (by exact_mod_cast ha_mono i) (hD_pos i.castSucc)]
      ring
    rw [hint_eq] at hsum_le
    dsimp only [g]
    linarith
  linarith [htail_res.2]

/-- Whole-sum ceiling with the Riesel–Vaughan / Platt–Trudgian `+ 2 √n` short-interval term
(`t3_pt.py` line 23: `4 / √X`):
if `π_{2,1}(n) ≤ C * n / (log n * (D + log n)) + 2 * √n` for all `n ≥ X ≥ 8`, then `S_{2,1}`
converges and `S_{2,1} ≤ S(X) - π(X)/X + (C / D) * log ((log X + D) / log X) + 4 / √X`. -/
theorem sgBrun_le_of_platt_trudgian_single_segment {X : ℕ} {C D : ℝ}
    (hX : 8 ≤ X) (hC : 0 ≤ C) (hD : 0 < D)
    (hbound : ∀ n, X ≤ n →
      (sgCount n : ℝ) ≤
        C * (n : ℝ) / (Real.log (n : ℝ) * (D + Real.log (n : ℝ))) + 2 * Real.sqrt (n : ℝ)) :
    Summable sgTerm ∧
      S21 ≤ sgSumR X - (sgCount X : ℝ) / (X : ℝ) +
        (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) +
        4 / Real.sqrt (X : ℝ) := by
  have hsqrt_step : ∀ {Y : ℕ}, X ≤ Y →
      ∑ k ∈ Finset.Ico X Y, (2 * Real.sqrt (k : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
        4 / Real.sqrt (X : ℝ) - 4 / Real.sqrt (Y : ℝ) := by
    intro Y hXY
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [← integral_two_sqrt_div_sq hXpos (by exact_mod_cast hXY)]
    induction Y, hXY using Nat.le_induction with
    | base => simp
    | succ m hXm ih =>
      rw [Finset.sum_Ico_succ_top hXm]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hint_s : ∀ a b : ℝ, 0 < a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => (2 * Real.sqrt t) / t ^ 2) MeasureTheory.volume a b := by
        intro a b ha hab
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        refine ContinuousOn.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
          (continuousOn_pow 2) ?_
        intro t ht
        exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_s (X : ℝ) (m : ℝ) hXpos (by exact_mod_cast hXm))
        (hint_s (m : ℝ) ((m + 1 : ℕ) : ℝ) hmpos (by exact_mod_cast Nat.le_succ m))).symm
      rw [hsplit]
      refine add_le_add ih ?_
      have hstep_int :
          (2 * Real.sqrt (m : ℝ)) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
            ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (2 * Real.sqrt (m : ℝ)) / t ^ 2 := by
        rw [← integral_inv_sq hmpos (by exact_mod_cast Nat.le_succ m),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        ring
      rw [hstep_int]
      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m) ?_
        (hint_s (m : ℝ) ((m + 1 : ℕ) : ℝ) hmpos (by exact_mod_cast Nat.le_succ m)) ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)]
        refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
        intro t ht
        exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hmpos ht.1))
      · intro t ht
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1) (by norm_num)) (sq_nonneg t)
  have hpi_over_Y : ∀ {Y : ℕ}, X ≤ Y →
      (sgCount Y : ℝ) / (Y : ℝ) ≤ C / (Real.log (Y : ℝ)) ^ 2 + 2 / Real.sqrt (Y : ℝ) := by
    intro Y hXY
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hY8 : (8 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast le_trans hX hXY
    have hlp : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    have h1 := hbound Y hXY
    have hle1 : C * (Y : ℝ) / (Real.log (Y : ℝ) * (D + Real.log (Y : ℝ))) ≤
        C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
      rw [sq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hlp hlp)
        (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hlp))
    have hsqrt_div : (2 * Real.sqrt (Y : ℝ)) / (Y : ℝ) = 2 / Real.sqrt (Y : ℝ) := by
      have hspos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYpos
      have hsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hYpos)
      field_simp
      linarith
    calc (sgCount Y : ℝ) / (Y : ℝ)
        ≤ (C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 + 2 * Real.sqrt (Y : ℝ)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hYpos)
      _ = C / (Real.log (Y : ℝ)) ^ 2 + (2 * Real.sqrt (Y : ℝ)) / (Y : ℝ) := by
          field_simp
      _ = C / (Real.log (Y : ℝ)) ^ 2 + 2 / Real.sqrt (Y : ℝ) := by rw [hsqrt_div]
  have hmain_bound : ∀ {Y : ℕ}, X ≤ Y →
      sgSumR Y ≤
        sgSumR X - (sgCount X : ℝ) / (X : ℝ) +
          (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) +
          4 / Real.sqrt (X : ℝ) + C / (Real.log (Y : ℝ)) ^ 2 := by
    intro Y hXY
    have habel := abel_reciprocal_sum_identity hXY
    have hsplit_sum :
        ∑ k ∈ Finset.Ico X Y, (sgCount k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
          (∑ k ∈ Finset.Ico X Y,
            (C * (k : ℝ) / (Real.log (k : ℝ) * (D + Real.log (k : ℝ)))) *
              (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) +
          (∑ k ∈ Finset.Ico X Y,
            (2 * Real.sqrt (k : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hXk : X ≤ k := (Finset.mem_Ico.mp hk).1
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hbound k hXk)
        (inv_sub_inv_succ_nonneg (le_trans (by decide : 1 ≤ 8) (le_trans hX hXk)))
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hsum_int := klyve_discrete_sum_le_integral hX hXY hC (le_of_lt hD)
    have hint_eq :
        ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) =
          C * ((1 / D) * Real.log ((Real.log (Y : ℝ) * (Real.log (X : ℝ) + D)) /
            (Real.log (X : ℝ) * (Real.log (Y : ℝ) + D)))) := by
      have hcongr :
          ∫ t in (X : ℝ)..(Y : ℝ), C / (t * Real.log t * (D + Real.log t)) =
            ∫ t in (X : ℝ)..(Y : ℝ), C * (1 / (t * Real.log t * (D + Real.log t))) := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_klyve_segment hX1 (by exact_mod_cast hXY) hD]
    have htail := klyve_segment_le_tail hX1 (Nat.cast_le.mpr hXY : (X : ℝ) ≤ (Y : ℝ)) hD
    have hklyve_sum :
        ∑ k ∈ Finset.Ico X Y,
          (C * (k : ℝ) / (Real.log (k : ℝ) * (D + Real.log (k : ℝ)))) *
            (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
          (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) := by
      rw [hint_eq] at hsum_int
      calc _ ≤ C * ((1 / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ))) :=
            le_trans hsum_int (mul_le_mul_of_nonneg_left htail hC)
        _ = (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) := by ring
    have hsqrt_nonneg : 0 ≤ 2 / Real.sqrt (Y : ℝ) := by positivity
    have h42 : (4 : ℝ) / Real.sqrt (Y : ℝ) = 2 * (2 / Real.sqrt (Y : ℝ)) := by ring
    have hpiY := hpi_over_Y hXY
    have hs := hsqrt_step hXY
    linarith
  set U := sgSumR X - (sgCount X : ℝ) / (X : ℝ) +
      (C / D) * Real.log ((Real.log (X : ℝ) + D) / Real.log (X : ℝ)) +
      4 / Real.sqrt (X : ℝ)
  have hsum : Summable sgTerm := by
    refine sg_summable_of_bounded X (U + C / (Real.log (X : ℝ)) ^ 2) ?_
    intro Y hXY
    have h1 := hmain_bound hXY
    have hX8 : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlog_mono : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hXY)
    have hdiv_le : C / (Real.log (Y : ℝ)) ^ 2 ≤ C / (Real.log (X : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left hC (sq_pos_of_pos hlogX_pos)
        (pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_mono 2)
    linarith
  refine ⟨hsum, ?_⟩
  have htend_sg : Filter.Tendsto sgSumR Filter.atTop (nhds S21) := by
    have h1 : Filter.Tendsto (fun n => ∑ p ∈ Finset.range (n + 1), sgTerm p)
        Filter.atTop (nhds S21) :=
      (hsum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.congr (fun n => (sgSumR_eq_sum_range n).symm)
  have htend_err : Filter.Tendsto (fun Y : ℕ => U + C / (Real.log (Y : ℝ)) ^ 2)
      Filter.atTop (nhds (U + 0)) := by
    refine Filter.Tendsto.const_add U ?_
    have hlog_top : Filter.Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsq_top : Filter.Tendsto (fun Y : ℕ => (Real.log (Y : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_mul_atTop₀ hlog_top hlog_top).congr (fun Y => (sq _).symm)
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul C (tendsto_inv_atTop_zero.comp hsq_top)
  rw [add_zero] at htend_err
  exact le_of_tendsto_of_tendsto htend_sg htend_err
    (Filter.eventually_atTop.mpr ⟨X, fun Y hXY => hmain_bound hXY⟩)

/-! ### 5. Parameterized `10^14` Enclosures and Wagstaff (2021) Gap Comparison -/

/-- Parameterized Landed Enclosure (`t2-1-reading.md` / `t2_tail.py`, Klyve Table 5):
given summability of `S_{2,1}`, the `10^14` `sg_sieve.c` fixed-point sums `SF14, SC14`, and
the `t2_tail.py` tail bound `S_{2,1} - S(10^14) ≤ 0.2919025`, proves both the 7-place enclosure
`1.4929175 < S_{2,1} < 1.7848201` and the 4-place enclosure `1.4929 < S_{2,1} < 1.7849`. -/
theorem sophie_germain_enclosure_landed
    (hsum : Summable sgTerm)
    (hSF : sumFloor (sgFinset (10 ^ 14)) = SF14)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = SC14)
    (htail : S21 - sgSumR (10 ^ 14) ≤ (2919025 : ℝ) / 10 ^ 7) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17848201 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17849 : ℝ) / 10000) := by
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hSF, hSC] at hfp
  rcases hfp with ⟨hfp1, hfp2⟩
  rcases record14_decimal_enclosure with ⟨hdec1, hdec2⟩
  have hlo : sgSumR (10 ^ 14) ≤ S21 := sgSumR_le_S21 hsum (10 ^ 14)
  have hlo7 : (14929175 : ℝ) / 10 ^ 7 < (14929175838939786984992 : ℝ) / 10 ^ 22 := by norm_num
  have hlo4 : (14929 : ℝ) / 10000 ≤ (14929175 : ℝ) / 10 ^ 7 := by norm_num
  have hhi7 : (14929175838939787001757 : ℝ) / 10 ^ 22 + (2919025 : ℝ) / 10 ^ 7 <
      (17848201 : ℝ) / 10 ^ 7 := by norm_num
  have hhi4 : (17848201 : ℝ) / 10 ^ 7 ≤ (17849 : ℝ) / 10000 := by norm_num
  have hS_lo7 : (14929175 : ℝ) / 10 ^ 7 < S21 :=
    lt_of_lt_of_le hlo7 (le_trans hdec1 (le_trans hfp1 hlo))
  refine ⟨⟨hS_lo7, by linarith⟩, ⟨lt_of_le_of_lt hlo4 hS_lo7, by linarith⟩⟩

/-- Parameterized Non-Shifted Platt–Trudgian Enclosure (`t3_pt.py`):
given summability, the `10^14` fixed-point sums, and the `t3_pt.py` tail bound
`S_{2,1} - S(10^14) ≤ 0.2899754`, proves `1.4929175 < S_{2,1} < 1.7828930` and
`1.4929 < S_{2,1} < 1.7829`. -/
theorem sophie_germain_enclosure_pt_nonshifted
    (hsum : Summable sgTerm)
    (hSF : sumFloor (sgFinset (10 ^ 14)) = SF14)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = SC14)
    (htail : S21 - sgSumR (10 ^ 14) ≤ (2899754 : ℝ) / 10 ^ 7) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17828930 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17829 : ℝ) / 10000) := by
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hSF, hSC] at hfp
  rcases hfp with ⟨hfp1, hfp2⟩
  rcases record14_decimal_enclosure with ⟨hdec1, hdec2⟩
  have hlo : sgSumR (10 ^ 14) ≤ S21 := sgSumR_le_S21 hsum (10 ^ 14)
  have hlo7 : (14929175 : ℝ) / 10 ^ 7 < (14929175838939786984992 : ℝ) / 10 ^ 22 := by norm_num
  have hlo4 : (14929 : ℝ) / 10000 ≤ (14929175 : ℝ) / 10 ^ 7 := by norm_num
  have hhi7 : (14929175838939787001757 : ℝ) / 10 ^ 22 + (2899754 : ℝ) / 10 ^ 7 <
      (17828930 : ℝ) / 10 ^ 7 := by norm_num
  have hhi4 : (17828930 : ℝ) / 10 ^ 7 ≤ (17829 : ℝ) / 10000 := by norm_num
  have hS_lo7 : (14929175 : ℝ) / 10 ^ 7 < S21 :=
    lt_of_lt_of_le hlo7 (le_trans hdec1 (le_trans hfp1 hlo))
  refine ⟨⟨hS_lo7, by linarith⟩, ⟨lt_of_le_of_lt hlo4 hS_lo7, by linarith⟩⟩

/-- Parameterized Shift-1 Enclosure (`t3-shift-1.md` / `t3_shift.py`, Klyve Lemma 3.3 intervals):
given summability, the `10^14` fixed-point sums, and the `t3_shift.py` tail bound
`S_{2,1} - S(10^14) ≤ 0.2855499`, proves `1.4929175 < S_{2,1} < 1.7784675` and
`1.4929 < S_{2,1} < 1.7785`. -/
theorem sophie_germain_enclosure_shift1
    (hsum : Summable sgTerm)
    (hSF : sumFloor (sgFinset (10 ^ 14)) = SF14)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = SC14)
    (htail : S21 - sgSumR (10 ^ 14) ≤ (2855499 : ℝ) / 10 ^ 7) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17784675 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17785 : ℝ) / 10000) := by
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hSF, hSC] at hfp
  rcases hfp with ⟨hfp1, hfp2⟩
  rcases record14_decimal_enclosure with ⟨hdec1, hdec2⟩
  have hlo : sgSumR (10 ^ 14) ≤ S21 := sgSumR_le_S21 hsum (10 ^ 14)
  have hlo7 : (14929175 : ℝ) / 10 ^ 7 < (14929175838939786984992 : ℝ) / 10 ^ 22 := by norm_num
  have hlo4 : (14929 : ℝ) / 10000 ≤ (14929175 : ℝ) / 10 ^ 7 := by norm_num
  have hhi7 : (14929175838939787001757 : ℝ) / 10 ^ 22 + (2855499 : ℝ) / 10 ^ 7 <
      (17784675 : ℝ) / 10 ^ 7 := by norm_num
  have hhi4 : (17784675 : ℝ) / 10 ^ 7 ≤ (17785 : ℝ) / 10000 := by norm_num
  have hS_lo7 : (14929175 : ℝ) / 10 ^ 7 < S21 :=
    lt_of_lt_of_le hlo7 (le_trans hdec1 (le_trans hfp1 hlo))
  refine ⟨⟨hS_lo7, by linarith⟩, ⟨lt_of_le_of_lt hlo4 hS_lo7, by linarith⟩⟩

/-- Parameterized Headline Stacked Enclosure (`closeout.md` §5 / `t3_stack.py`, Shift-1 +
Riesel–Vaughan (3.20) in Platt–Trudgian form):
given summability, the `10^14` fixed-point sums, and the `t3_stack.py` tail bound
`S_{2,1} - S(10^14) ≤ 0.2838127`, proves `1.4929175 < S_{2,1} < 1.7767303` and
`1.4929 < S_{2,1} < 1.7768`. -/
theorem sophie_germain_enclosure_pt
    (hsum : Summable sgTerm)
    (hSF : sumFloor (sgFinset (10 ^ 14)) = SF14)
    (hSC : sumCeil (sgFinset (10 ^ 14)) = SC14)
    (htail : S21 - sgSumR (10 ^ 14) ≤ (2838127 : ℝ) / 10 ^ 7) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17767303 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17768 : ℝ) / 10000) := by
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hSF, hSC] at hfp
  rcases hfp with ⟨hfp1, hfp2⟩
  rcases record14_decimal_enclosure with ⟨hdec1, hdec2⟩
  have hlo : sgSumR (10 ^ 14) ≤ S21 := sgSumR_le_S21 hsum (10 ^ 14)
  have hlo7 : (14929175 : ℝ) / 10 ^ 7 < (14929175838939786984992 : ℝ) / 10 ^ 22 := by norm_num
  have hlo4 : (14929 : ℝ) / 10000 ≤ (14929175 : ℝ) / 10 ^ 7 := by norm_num
  have hhi7 : (14929175838939787001757 : ℝ) / 10 ^ 22 + (2838127 : ℝ) / 10 ^ 7 <
      (17767303 : ℝ) / 10 ^ 7 := by norm_num
  have hhi4 : (17767303 : ℝ) / 10 ^ 7 ≤ (17768 : ℝ) / 10000 := by norm_num
  have hS_lo7 : (14929175 : ℝ) / 10 ^ 7 < S21 :=
    lt_of_lt_of_le hlo7 (le_trans hdec1 (le_trans hfp1 hlo))
  refine ⟨⟨hS_lo7, by linarith⟩, ⟨lt_of_le_of_lt hlo4 hS_lo7, by linarith⟩⟩

/-- Exact quantitative gap comparison against Wagstaff (2021) Theorem 4 (`[1.4898, 1.8027]`,
width `0.3129`):
1. Strict nested width ordering: stacked `0.2839 < 0.2856` (Shift-1) `< 0.2920` (landed)
   `< 0.3129` (Wagstaff 2021).
2. Exact relative gap cut `(0.3129 - 0.2839) / 0.3129 = 290 / 3129 > 9.268%` (the exact value
   rounded to `~10%` in summary headlines).
3. Wagstaff's gap is strictly more than `10.2%` wider than the stacked gap (`3129 / 2839 > 1.102`). -/
theorem gap_comparison_vs_wagstaff :
    ((17768 : ℝ) / 10000 - 14929 / 10000 = 2839 / 10000) ∧
    ((18027 : ℝ) / 10000 - 14898 / 10000 = 3129 / 10000) ∧
    ((2839 : ℝ) / 10000 < 2856 / 10000 ∧ (2856 : ℝ) / 10000 < 2920 / 10000 ∧
      (2920 : ℝ) / 10000 < 3129 / 10000) ∧
    (((3129 : ℝ) / 10000 - 2839 / 10000) / (3129 / 10000) > 9268 / 100000) ∧
    ((3129 : ℝ) / 2839 > 1102 / 1000) := by
  norm_num

end SophieGermainBrun
