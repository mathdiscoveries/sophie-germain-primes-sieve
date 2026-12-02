module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.TailBounds
public import SophieGermainBrun.Hypotheses

import Mathlib.Tactic

/-!
# Real-number lemmas behind the kernel-checked tail certificates

1. Counting: `π(k) - π(X) ≤ k - X`.
2. Logarithms: the series bounds `logLo u ≤ log (1 + u) ≤ logUp u` (`0 ≤ u < 1`), the lower
   values of `log 2` and `log 3`, and the 3-smooth lower value `smoothLog ≤ log v`.
3. Platt–Trudgian: `FloQ s ℓ p5 p2 ≤ F(x)` for `x ≥ v` with `(p5 / 2^20)^5 ≤ v`, `p2^2 ≤ v`,
   `log x ≥ s` and `log x ≥ ℓ`.
4. The sieve density `φ_B(y) = y / (log y (B + log y))`: its derivative
   `AhatR (log y) B`, which falls on `log y ≥ 24`, so `φ_B` lies below its tangents there;
   the affine majorant `φ_B(y) ≤ AhatR λ B · y + m · KhatR λ B` for `λ ≤ log m`; and
   `2 √y ≤ y / r + r`.
5. One Abel piece: if `π(k) - π(X) ≤ A (k - X) + K` on `[a, b)`, its contribution is at most
   `(K - A X)(1/a - 1/b) + A (log b - log a)`.
6. The multi-segment Riesel–Vaughan tail `rvTailCF` past a cut point and the limit step that
   turns a bound on every partial sum into a bound on `S_{2,1}`.
7. The cut points `⌈e^s⌉`: `s ≤ log ⌈e^s⌉ ≤ s + 10^-10` (`s ≥ 24`) and `expLo s ≤ e^s`.
-/

@[expose] public section

namespace SophieGermainBrun

open Finset

/-! ### 1. Counting -/

/-- At most one new Sophie Germain prime per step: `π(k) - π(X) ≤ k - X`. -/
theorem sgCount_sub_le {X k : ℕ} (h : X ≤ k) :
    (sgCount k : ℝ) - (sgCount X : ℝ) ≤ (k : ℝ) - (X : ℝ) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ m hXm ih =>
    rw [sgCount_succ]
    split_ifs <;> push_cast <;> linarith

/-- `π_{2,1}(0) = 0`. -/
theorem sgCount_zero : sgCount 0 = 0 := by
  decide

/-! ### 2. Logarithms -/

/-- The rational partial sum `logSer u n` is `∑_{i<n} (-1)^i u^(i+1) / (i+1)`. -/
theorem logSer_cast (u : ℚ) : ∀ n : ℕ, ((TailCert.logSer u n : ℚ) : ℝ) =
    -∑ i ∈ range n, (-(u : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)
  | 0 => by simp [TailCert.logSer]
  | n + 1 => by
    rw [sum_range_succ, neg_add, ← logSer_cast u n]
    rcases Nat.even_or_odd n with hn | hn
    · have h1 : n % 2 = 0 := Nat.even_iff.mp hn
      simp only [TailCert.logSer, ite_eq_left h1]
      push_cast
      rw [hn.add_one.neg_pow]
      ring
    · have h1 : ¬ n % 2 = 0 := by
        rw [Nat.odd_iff] at hn
        omega
      simp only [TailCert.logSer, ite_eq_right h1]
      push_cast
      rw [hn.add_one.neg_pow]
      ring

/-- The alternating series of `log (1 + u)` with its remainder bound (`0 ≤ u < 1`). -/
theorem abs_log_one_add_sub_logSer {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    |Real.log (1 + u) - -∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)| ≤
      u ^ (n + 1) / (1 - u) := by
  have habs : |(-u)| < 1 := by
    rw [abs_neg, abs_of_nonneg h0]
    exact h1
  have h := Real.abs_log_sub_add_sum_range_le habs n
  have e1 : |(-u)| = u := by rw [abs_neg, abs_of_nonneg h0]
  rw [e1] at h
  have e : Real.log (1 + u) - -∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) =
      (∑ i ∈ range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -u) := by
    rw [sub_neg_eq_add 1 u]
    ring
  rw [e]
  exact h

/-- `logLo u ≤ log (1 + u)` for `0 ≤ u < 1`. -/
theorem logLo_le_log {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) :
    ((TailCert.logLo u : ℚ) : ℝ) ≤ Real.log (1 + u) := by
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := abs_log_one_add_sub_logSer hu0 hu1 8
  rw [← logSer_cast u 8] at h
  have hc : ((TailCert.logLo u : ℚ) : ℝ) =
      ((TailCert.logSer u 8 : ℚ) : ℝ) - (u : ℝ) ^ 9 / (1 - u) := by
    simp only [TailCert.logLo]
    push_cast
    try ring
  rw [hc]
  linarith [(abs_sub_le_iff.mp h).2]

/-- `log (1 + u) ≤ logUp u` for `0 ≤ u < 1`. -/
theorem log_le_logUp {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) :
    Real.log (1 + u) ≤ ((TailCert.logUp u : ℚ) : ℝ) := by
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu1 : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := abs_log_one_add_sub_logSer hu0 hu1 20
  rw [← logSer_cast u 20] at h
  have hc : ((TailCert.logUp u : ℚ) : ℝ) =
      ((TailCert.logSer u 20 : ℚ) : ℝ) + (u : ℝ) ^ 21 / (1 - u) := by
    simp only [TailCert.logUp]
    push_cast
    try ring
  rw [hc]
  linarith [(abs_sub_le_iff.mp h).1]

/-- `L2lo = 0.6931471803 ≤ log 2` (Mathlib `Real.log_two_gt_d9`). -/
theorem L2lo_le_log_two : ((TailCert.L2lo : ℚ) : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  have e : ((TailCert.L2lo : ℚ) : ℝ) = 0.6931471803 := by
    norm_num [TailCert.L2lo]
  rw [e]
  exact h.le

/-- `L3lo ≤ log 3 = 2 log 2 + log (3/4)`, with `log (3/4)` bounded by 20 terms of its series. -/
theorem L3lo_le_log_three : ((TailCert.L3lo : ℚ) : ℝ) ≤ Real.log 3 := by
  have hq : |(1 / 4 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have h := Real.abs_log_sub_add_sum_range_le hq 20
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  have h2 := Real.log_two_gt_d9
  have e3 : Real.log 3 = 2 * Real.log 2 + Real.log (1 - 1 / 4) := by
    have e : (3 : ℝ) = 2 ^ 2 * (1 - 1 / 4) := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [e3]
  generalize Real.log (1 - 1 / 4) = L at h ⊢
  generalize Real.log 2 = L2 at h2 ⊢
  have hlo := (abs_le.mp h).1
  simp only [sum_range_succ, sum_range_zero] at hlo
  norm_num [TailCert.L3lo] at hlo h2 ⊢
  linarith

/-- The 3-smooth lower value: if `smoothOK v α β un`, then `smoothLog α β un ≤ log v`. -/
theorem smoothLog_le_log {v α β un : ℕ} (h : TailCert.smoothOK v α β un = true) :
    ((TailCert.smoothLog α β un : ℚ) : ℝ) ≤ Real.log v := by
  simp only [TailCert.smoothOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsv, hun⟩, hu27⟩ := h
  have hspos : 0 < 2 ^ α * 3 ^ β := by positivity
  have hsR : (0 : ℝ) < ((2 ^ α * 3 ^ β : ℕ) : ℝ) := by exact_mod_cast hspos
  have hvR : ((2 ^ α * 3 ^ β : ℕ) : ℝ) ≤ v := by exact_mod_cast hsv
  have hu0 : (0 : ℚ) ≤ (un : ℚ) / 2 ^ 30 := by positivity
  have hu1 : (un : ℚ) / 2 ^ 30 < 1 := by
    rw [div_lt_one (by positivity)]
    have : (un : ℚ) < 2 ^ 27 := by exact_mod_cast hu27
    linarith
  have hlogLo := logLo_le_log hu0 hu1
  have hmulN : ((un * (2 ^ α * 3 ^ β) : ℕ) : ℝ) ≤ (((v - 2 ^ α * 3 ^ β) * 2 ^ 30 : ℕ) : ℝ) := by
    exact_mod_cast hun
  have hmul : (1 + (((un : ℚ) / 2 ^ 30 : ℚ) : ℝ)) * ((2 ^ α * 3 ^ β : ℕ) : ℝ) ≤ v := by
    push_cast [Nat.cast_sub hsv] at hmulN ⊢
    have h30 : (0 : ℝ) < 2 ^ 30 := by positivity
    have : (un : ℝ) / 2 ^ 30 * (2 ^ α * 3 ^ β) ≤ (v : ℝ) - 2 ^ α * 3 ^ β := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h30]
      linarith
    linarith
  have hlogv := Real.log_le_log (by positivity) hmul
  rw [Real.log_mul (by positivity) (ne_of_gt hsR)] at hlogv
  have hlogs : Real.log ((2 ^ α * 3 ^ β : ℕ) : ℝ) = α * Real.log 2 + β * Real.log 3 := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hlogs] at hlogv
  have hα : (α : ℝ) * ((TailCert.L2lo : ℚ) : ℝ) ≤ α * Real.log 2 :=
    mul_le_mul_of_nonneg_left L2lo_le_log_two (by positivity)
  have hβ : (β : ℝ) * ((TailCert.L3lo : ℚ) : ℝ) ≤ β * Real.log 3 :=
    mul_le_mul_of_nonneg_left L3lo_le_log_three (by positivity)
  have hc : ((TailCert.smoothLog α β un : ℚ) : ℝ) = (α : ℝ) * ((TailCert.L2lo : ℚ) : ℝ) +
      (β : ℝ) * ((TailCert.L3lo : ℚ) : ℝ) + ((TailCert.logLo ((un : ℚ) / 2 ^ 30) : ℚ) : ℝ) := by
    simp only [TailCert.smoothLog]
    push_cast
    try ring
  rw [hc]
  linarith

/-- A positive natural number with `log n ≥ 24` is at least `8`. -/
theorem eight_le_of_log {n : ℕ} (h : (24 : ℝ) ≤ Real.log n) : 8 ≤ n := by
  by_contra hn
  push Not at hn
  have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero] at h
    linarith
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
    have h1 := Real.log_le_sub_one_of_pos hnpos
    linarith

/-! ### 3. Platt–Trudgian's `F` -/

/-- `FloQ s ℓ p5 p2 ≤ F(x)` whenever `x ≥ v`, `(p5 / 2^20)^5 ≤ v`, `p2^2 ≤ v`,
`log x ≥ s > 0` and `log x ≥ ℓ > 0`. -/
theorem FloQ_le_ptF {s ℓ : ℚ} {p5 p2 v : ℕ} {x : ℝ} (hp5 : 0 < p5) (hp5v : p5 ^ 5 ≤ v * 2 ^ 100)
    (hp2 : 0 < p2) (hp2v : p2 ^ 2 ≤ v) (hvx : (v : ℝ) ≤ x) (hs : 0 < s) (hℓ : 0 < ℓ)
    (hsx : (s : ℝ) ≤ Real.log x) (hℓx : (ℓ : ℝ) ≤ Real.log x) :
    ((TailCert.FloQ s ℓ p5 p2 : ℚ) : ℝ) ≤ ptF x := by
  unfold ptF
  refine le_trans ?_ (le_max_right _ _)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hlog : 0 < Real.log x := lt_of_lt_of_le hsR hsx
  have hp5R : (0 : ℝ) < (p5 : ℝ) / 2 ^ 20 := by
    have : (0 : ℝ) < p5 := by exact_mod_cast hp5
    exact div_pos this (by norm_num)
  have hp2R : (0 : ℝ) < p2 := by exact_mod_cast hp2
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg v) hvx
  have h5 : ((p5 : ℝ) / 2 ^ 20) ^ 5 ≤ x := by
    have hc : ((p5 ^ 5 : ℕ) : ℝ) ≤ ((v * 2 ^ 100 : ℕ) : ℝ) := by exact_mod_cast hp5v
    push_cast at hc
    rw [div_pow, div_le_iff₀ (by positivity)]
    have e : ((2 : ℝ) ^ 20) ^ 5 = 2 ^ 100 := by norm_num
    rw [e]
    nlinarith
  have hroot : (p5 : ℝ) / 2 ^ 20 ≤ x ^ ((1 : ℝ) / 5) := by
    have e : (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc (p5 : ℝ) / 2 ^ 20 = (((p5 : ℝ) / 2 ^ 20) ^ 5) ^ ((5 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast hp5R.le (by norm_num)).symm
      _ ≤ x ^ ((5 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h5 (by positivity)
  have hsq : (p2 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt' hp2R]
    have hc : ((p2 ^ 2 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hp2v
    push_cast at hc
    linarith
  have hA7 : ((TailCert.ptA7 : ℚ) : ℝ) ≤ 0 := by norm_num [TailCert.ptA7]
  have hA8 : (0 : ℝ) ≤ ((TailCert.ptA8 : ℚ) : ℝ) := by norm_num [TailCert.ptA8]
  have hA9 : (0 : ℝ) ≤ ((TailCert.ptA9 : ℚ) : ℝ) := by norm_num [TailCert.ptA9]
  have t7 : ((TailCert.ptA7 : ℚ) : ℝ) / s ≤ ((TailCert.ptA7 : ℚ) : ℝ) / Real.log x := by
    rw [div_le_div_iff₀ hsR hlog]
    exact mul_le_mul_of_nonpos_left hsx hA7
  have t8 : ((TailCert.ptA8 : ℚ) : ℝ) / (x ^ ((1 : ℝ) / 5) * Real.log x) ≤
      ((TailCert.ptA8 : ℚ) : ℝ) / ((p5 : ℝ) / 2 ^ 20 * ℓ) :=
    div_le_div_of_nonneg_left hA8 (mul_pos hp5R hℓR)
      (mul_le_mul hroot hℓx hℓR.le (Real.rpow_nonneg hx0 _))
  have t9 : ((TailCert.ptA9 : ℚ) : ℝ) / (Real.sqrt x * Real.log x) ≤
      ((TailCert.ptA9 : ℚ) : ℝ) / ((p2 : ℝ) * ℓ) :=
    div_le_div_of_nonneg_left hA9 (mul_pos hp2R hℓR)
      (mul_le_mul hsq hℓx hℓR.le (Real.sqrt_nonneg x))
  have hc : ((TailCert.FloQ s ℓ p5 p2 : ℚ) : ℝ) = ((TailCert.ptA6 : ℚ) : ℝ) +
      ((TailCert.ptA7 : ℚ) : ℝ) / s - ((TailCert.ptA8 : ℚ) : ℝ) / ((p5 : ℝ) / 2 ^ 20 * ℓ) -
      ((TailCert.ptA9 : ℚ) : ℝ) / ((p2 : ℝ) * ℓ) := by
    simp only [TailCert.FloQ]
    push_cast
    try ring
  rw [hc]
  linarith

/-! ### 4. The sieve density and its tangents -/

/-- The sieve density `φ_B(y) = y / (log y (B + log y))`. -/
noncomputable def phiB (B y : ℝ) : ℝ := y / (Real.log y * (B + Real.log y))

/-- `φ_B'(y)` at `log y = σ`: `1 / (σ (σ + B)) - (2σ + B) / (σ (σ + B))^2`. -/
noncomputable def AhatR (σ B : ℝ) : ℝ := 1 / (σ * (σ + B)) - (2 * σ + B) / (σ * (σ + B)) ^ 2

/-- Intercept factor of the tangent at `log y = σ`: `(2σ + B) / (σ (σ + B))^2`. -/
noncomputable def KhatR (σ B : ℝ) : ℝ := (2 * σ + B) / (σ * (σ + B)) ^ 2

/-- The rational `Ahat` is `AhatR` at rational arguments. -/
theorem Ahat_cast (σ B : ℚ) : ((TailCert.Ahat σ B : ℚ) : ℝ) = AhatR σ B := by
  simp only [TailCert.Ahat, AhatR]
  push_cast
  try ring

/-- The rational `Khat` is `KhatR` at rational arguments. -/
theorem Khat_cast (σ B : ℚ) : ((TailCert.Khat σ B : ℚ) : ℝ) = KhatR σ B := by
  simp only [TailCert.Khat, KhatR]
  push_cast
  try ring

/-- `AhatR σ B = (1/σ)(1/(σ+B))(1 - 1/σ - 1/(σ+B))`. -/
theorem AhatR_eq {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) :
    AhatR σ B = (1 / σ) * (1 / (σ + B)) * (1 - 1 / σ - 1 / (σ + B)) := by
  have h1 : σ ≠ 0 := ne_of_gt hσ
  have h2 : σ + B ≠ 0 := ne_of_gt (by linarith)
  unfold AhatR
  field_simp
  ring

/-- `u w (1 - u - w)` grows in each of `u, w ∈ [0, 1/24]`. -/
theorem uw_mono {u1 u2 w1 w2 : ℝ} (hu : u2 ≤ u1) (hw : w2 ≤ w1) (hu2 : 0 ≤ u2) (hw2 : 0 ≤ w2)
    (hu1 : u1 ≤ 1 / 24) (hw1 : w1 ≤ 1 / 24) :
    u2 * w2 * (1 - u2 - w2) ≤ u1 * w1 * (1 - u1 - w1) := by
  have step1 : u2 * w2 * (1 - u2 - w2) ≤ u1 * w2 * (1 - u1 - w2) := by
    have e : u1 * w2 * (1 - u1 - w2) - u2 * w2 * (1 - u2 - w2) =
        w2 * (u1 - u2) * (1 - u1 - u2 - w2) := by ring
    have : 0 ≤ w2 * (u1 - u2) * (1 - u1 - u2 - w2) :=
      mul_nonneg (mul_nonneg hw2 (by linarith)) (by linarith)
    linarith
  have step2 : u1 * w2 * (1 - u1 - w2) ≤ u1 * w1 * (1 - u1 - w1) := by
    have e : u1 * w1 * (1 - u1 - w1) - u1 * w2 * (1 - u1 - w2) =
        u1 * (w1 - w2) * (1 - u1 - w1 - w2) := by ring
    have : 0 ≤ u1 * (w1 - w2) * (1 - u1 - w1 - w2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  linarith

/-- `AhatR` falls in `σ` on `σ ≥ 24` (for `B ≥ 0`). -/
theorem AhatR_anti {σ₁ σ₂ B : ℝ} (h1 : 24 ≤ σ₁) (h12 : σ₁ ≤ σ₂) (hB : 0 ≤ B) :
    AhatR σ₂ B ≤ AhatR σ₁ B := by
  have hσ1 : 0 < σ₁ := by linarith
  have hσ2 : 0 < σ₂ := by linarith
  rw [AhatR_eq hσ1 hB, AhatR_eq hσ2 hB]
  exact uw_mono (one_div_le_one_div_of_le hσ1 h12)
    (one_div_le_one_div_of_le (by linarith) (by linarith))
    (le_of_lt (one_div_pos.mpr hσ2)) (le_of_lt (one_div_pos.mpr (by linarith)))
    (one_div_le_one_div_of_le (by norm_num) h1)
    (one_div_le_one_div_of_le (by norm_num) (by linarith))

/-- `φ_B` has derivative `AhatR (log t) B` at every `t > 1` (`B ≥ 0`). -/
theorem hasDerivAt_phiB {B t : ℝ} (hB : 0 ≤ B) (ht : 1 < t) :
    HasDerivAt (phiB B) (AhatR (Real.log t) B) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hDlog_pos : 0 < B + Real.log t := by linarith
  have hden_ne : Real.log t * (B + Real.log t) ≠ 0 := ne_of_gt (mul_pos hlog_pos hDlog_pos)
  have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have hd_add : HasDerivAt (fun x => B + Real.log x) t⁻¹ t := hd_log.const_add B
  have hd_den : HasDerivAt (fun x => Real.log x * (B + Real.log x))
      (t⁻¹ * (B + Real.log t) + Real.log t * t⁻¹) t := hd_log.mul hd_add
  have hd_f : HasDerivAt (phiB B)
      ((1 * (Real.log t * (B + Real.log t)) -
          t * (t⁻¹ * (B + Real.log t) + Real.log t * t⁻¹)) /
        (Real.log t * (B + Real.log t)) ^ 2) t :=
    (hasDerivAt_id t).div hd_den hden_ne
  convert hd_f using 1
  have h1 : Real.log t ≠ 0 := ne_of_gt hlog_pos
  have h2 : Real.log t + B ≠ 0 := ne_of_gt (by linarith)
  have h3 : B + Real.log t ≠ 0 := ne_of_gt hDlog_pos
  unfold AhatR
  field_simp
  ring

/-- `1 < t` whenever `0 < t` and `24 ≤ log t`. -/
theorem one_lt_of_log_ge {t : ℝ} (ht : 0 < t) (h : 24 ≤ Real.log t) : 1 < t := by
  by_contra hn
  push Not at hn
  have := Real.log_nonpos ht.le hn
  linarith

/-- On `log ≥ 24`, `φ_B` lies below its tangent at `m`. -/
theorem phiB_le_tangent {B y m : ℝ} (hB : 0 ≤ B) (hy0 : 0 < y) (hm0 : 0 < m)
    (hy : 24 ≤ Real.log y) (hm : 24 ≤ Real.log m) :
    phiB B y ≤ phiB B m + AhatR (Real.log m) B * (y - m) := by
  have hpos : ∀ t, min y m ≤ t → 0 < t := fun t ht => lt_of_lt_of_le (lt_min hy0 hm0) ht
  have hlog_ge : ∀ t, min y m ≤ t → 24 ≤ Real.log t := by
    intro t ht
    rcases min_choice y m with hmin | hmin <;> rw [hmin] at ht
    · exact le_trans hy (Real.log_le_log (by linarith) ht)
    · exact le_trans hm (Real.log_le_log (by linarith) ht)
  have hderiv : ∀ t, min y m ≤ t → HasDerivAt (phiB B) (AhatR (Real.log t) B) t :=
    fun t ht => hasDerivAt_phiB hB (one_lt_of_log_ge (hpos t ht) (hlog_ge t ht))
  rcases lt_trichotomy y m with hlt | heq | hgt
  · have hmin : min y m = y := min_eq_left hlt.le
    have hcont : ContinuousOn (phiB B) (Set.Icc y m) := fun t ht =>
      (hderiv t (by rw [hmin]; exact ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (phiB B) (fun t => AhatR (Real.log t) B)
      hlt hcont (fun t ht => hderiv t (by rw [hmin]; exact ht.1.le))
    rw [eq_div_iff (by linarith)] at hcd
    have hcm : Real.log c ≤ Real.log m := Real.log_le_log (by linarith [hc.1]) hc.2.le
    have hA : AhatR (Real.log m) B ≤ AhatR (Real.log c) B :=
      AhatR_anti (hlog_ge c (by rw [hmin]; exact hc.1.le)) hcm hB
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ m - y)
    linarith
  · subst heq
    simp
  · have hmin : min y m = m := min_eq_right hgt.le
    have hcont : ContinuousOn (phiB B) (Set.Icc m y) := fun t ht =>
      (hderiv t (by rw [hmin]; exact ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (phiB B) (fun t => AhatR (Real.log t) B)
      hgt hcont (fun t ht => hderiv t (by rw [hmin]; exact ht.1.le))
    rw [eq_div_iff (by linarith)] at hcd
    have hcm : Real.log m ≤ Real.log c := Real.log_le_log (by linarith) hc.1.le
    have hA : AhatR (Real.log c) B ≤ AhatR (Real.log m) B := AhatR_anti hm hcm hB
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ y - m)
    linarith

/-- The affine majorant: for `24 ≤ λ ≤ log m` and `log y ≥ 24`,
`φ_B(y) ≤ AhatR λ B · y + m · KhatR λ B` (the tangent at `e^λ ≤ m`). -/
theorem phiB_le_affine {B y lam m : ℝ} (hB : 0 ≤ B) (hlam : 24 ≤ lam) (hlm : lam ≤ Real.log m)
    (hm0 : 0 < m) (hy0 : 0 < y) (hy : 24 ≤ Real.log y) :
    phiB B y ≤ AhatR lam B * y + m * KhatR lam B := by
  have hlogm' : Real.log (Real.exp lam) = lam := Real.log_exp lam
  have ht := phiB_le_tangent (m := Real.exp lam) hB hy0 (Real.exp_pos lam) hy
    (by rw [hlogm']; exact hlam)
  rw [hlogm'] at ht
  have hm'm : Real.exp lam ≤ m := by
    rw [← Real.exp_log hm0]
    exact Real.exp_le_exp.mpr hlm
  have hK : 0 ≤ KhatR lam B := by
    unfold KhatR
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hid : phiB B (Real.exp lam) + AhatR lam B * (y - Real.exp lam) =
      AhatR lam B * y + Real.exp lam * KhatR lam B := by
    have h1 : lam ≠ 0 := ne_of_gt (by linarith)
    have h2 : lam + B ≠ 0 := ne_of_gt (by linarith)
    have h3 : B + lam ≠ 0 := ne_of_gt (by linarith)
    unfold phiB AhatR KhatR
    rw [hlogm']
    field_simp
    ring
  have := mul_le_mul_of_nonneg_right hm'm hK
  linarith

/-- `φ_B(y)` falls as `B` grows (`log y > 0`, `0 ≤ B ≤ B'`). -/
theorem phiB_anti_B {B B' y : ℝ} (hB : 0 ≤ B) (hBB : B ≤ B') (hy : 0 < Real.log y) (hy0 : 0 ≤ y) :
    phiB B' y ≤ phiB B y := by
  unfold phiB
  exact div_le_div_of_nonneg_left hy0 (mul_pos hy (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hy.le)

/-- `2 √y ≤ y / r + r` for `y ≥ 0`, `r > 0`. -/
theorem two_sqrt_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) : 2 * Real.sqrt y ≤ y / r + r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hs : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have key : 2 * Real.sqrt y * r ≤ y + r * r := by
    nlinarith [sq_nonneg (Real.sqrt y - r)]
  calc 2 * Real.sqrt y = 2 * Real.sqrt y * r / r := (mul_div_cancel_right₀ _ hr0).symm
    _ ≤ (y + r * r) / r := div_le_div_of_nonneg_right key hr.le
    _ = y / r + r := by rw [add_div, mul_self_div_self]

/-! ### 5. One Abel piece -/

/-- `∑_{k ∈ [a, b)} 1 / (k + 1) ≤ log b - log a` (`1 ≤ a ≤ b`). -/
theorem sum_inv_succ_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [sum_Ico_succ_top ham]
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
      push_cast
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m / (m + 1) from div_pos hm (by linarith))
      rw [Real.log_div (ne_of_gt hm) (by positivity)] at h
      have e : (m : ℝ) / (m + 1) - 1 = -(1 / (m + 1)) := by
        rw [div_sub_one (by positivity)]
        ring
      linarith
    linarith

/-- One Abel piece: if `π(k) - π(X) ≤ A (k - X) + K` on `[a, b)` with `A ≥ 0`, then
`∑_{k ∈ [a, b)} (π(k) - π(X)) (1/k - 1/(k+1)) ≤ (K - A X)(1/a - 1/b) + A (log b - log a)`. -/
theorem piece_abel_le {X a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {A K : ℝ} (hA : 0 ≤ A)
    (hcount : ∀ k, a ≤ k → k < b →
      (sgCount k : ℝ) - (sgCount X : ℝ) ≤ A * ((k : ℝ) - X) + K) :
    ∑ k ∈ Ico a b, ((sgCount k : ℝ) - (sgCount X : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      (K - A * X) * (1 / (a : ℝ) - 1 / (b : ℝ)) + A * (Real.log b - Real.log a) := by
  calc _ ≤ ∑ k ∈ Ico a b, (A * ((k : ℝ) - X) + K) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        refine sum_le_sum (fun k hk => ?_)
        have hak := (mem_Ico.mp hk).1
        exact mul_le_mul_of_nonneg_right (hcount k hak (mem_Ico.mp hk).2)
          (inv_sub_inv_succ_nonneg (le_trans ha hak))
    _ = ∑ k ∈ Ico a b, ((K - A * X) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) +
          A * (1 / ((k : ℝ) + 1))) := by
        refine sum_congr rfl (fun k hk => ?_)
        have hak := (mem_Ico.mp hk).1
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    _ = (K - A * X) * (1 / (a : ℝ) - 1 / (b : ℝ)) + A * ∑ k ∈ Ico a b, 1 / ((k : ℝ) + 1) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_Ico_inv_sub_inv hab]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_inv_succ_le_log ha hab) hA)

/-! ### 6. The multi-segment Riesel–Vaughan tail and the limit step -/

/-- Closed form of the tail past `a` with constant `D`, then one segment per `(a', D')`:
`(C / D) log (log a' (log a + D) / (log a (log a' + D))) + …`, ending with
`(C / D_last) log ((log a_last + D_last) / log a_last)`. -/
noncomputable def rvTailCF (C : ℝ) : ℕ → ℝ → List (ℕ × ℝ) → ℝ
  | a, D, [] => C / D * Real.log ((Real.log a + D) / Real.log a)
  | a, D, (a', D') :: rest =>
      C / D * Real.log (Real.log a' * (Real.log a + D) / (Real.log a * (Real.log a' + D))) +
        rvTailCF C a' D' rest

/-- The sieve bound with constant `D` on `[a, a')` for each segment, the last to infinity. -/
def RvTailValid (C : ℝ) : ℕ → ℝ → List (ℕ × ℝ) → Prop
  | a, D, [] => 8 ≤ a ∧ 0 < D ∧ ∀ n, a ≤ n →
      (sgCount n : ℝ) ≤ C * n / (Real.log n * (D + Real.log n)) + 2 * Real.sqrt n
  | a, D, (a', D') :: rest => 8 ≤ a ∧ 0 < D ∧ a ≤ a' ∧ (∀ n, a ≤ n → n < a' →
      (sgCount n : ℝ) ≤ C * n / (Real.log n * (D + Real.log n)) + 2 * Real.sqrt n) ∧
      RvTailValid C a' D' rest

/-- The Klyve integral `∫_a^b C / (t log t (D + log t))` in closed form. -/
theorem integral_klyve_const {a b : ℕ} {C D : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) (hD : 0 < D) :
    ∫ t in (a : ℝ)..(b : ℝ), C / (t * Real.log t * (D + Real.log t)) =
      C / D * Real.log (Real.log b * (Real.log a + D) / (Real.log a * (Real.log b + D))) := by
  have h1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hcongr : ∫ t in (a : ℝ)..(b : ℝ), C / (t * Real.log t * (D + Real.log t)) =
      ∫ t in (a : ℝ)..(b : ℝ), C * (1 / (t * Real.log t * (D + Real.log t))) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_klyve_segment h1 (by exact_mod_cast hab) hD]
  ring

/-- Each closed-form term is nonnegative. -/
theorem klyve_log_nonneg {a b : ℕ} {D : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) (hD : 0 < D) :
    0 ≤ Real.log (Real.log b * (Real.log a + D) / (Real.log a * (Real.log b + D))) := by
  have h1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hla : 0 < Real.log a := Real.log_pos h1
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by exact_mod_cast hab)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith

/-- The tail closed form is nonnegative. -/
theorem rvTailCF_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∀ (segs : List (ℕ × ℝ)) (a : ℕ) (D : ℝ), RvTailValid C a D segs → 0 ≤ rvTailCF C a D segs
  | [], a, D, h => by
    obtain ⟨ha, hD, -⟩ := h
    have h1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
    have hla : 0 < Real.log a := Real.log_pos h1
    simp only [rvTailCF]
    refine mul_nonneg (div_nonneg hC hD.le) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hla, one_mul]
    linarith
  | (a', D') :: rest, a, D, h => by
    obtain ⟨ha, hD, haa, -, hrest⟩ := h
    simp only [rvTailCF]
    exact add_nonneg (mul_nonneg (div_nonneg hC hD.le) (klyve_log_nonneg ha haa hD))
      (rvTailCF_nonneg hC rest a' D' hrest)

/-- A pointwise consequence of validity: `π(n) ≤ C n / (log n)^2 + 2 √n` for `n ≥ a`. -/
theorem rvValid_point {C : ℝ} (hC : 0 ≤ C) :
    ∀ (segs : List (ℕ × ℝ)) (a : ℕ) (D : ℝ), RvTailValid C a D segs → ∀ n, a ≤ n →
      (sgCount n : ℝ) ≤ C * n / (Real.log n) ^ 2 + 2 * Real.sqrt n := by
  have key : ∀ (n : ℕ) (D : ℝ), 8 ≤ n → 0 ≤ D →
      C * n / (Real.log n * (D + Real.log n)) ≤ C * n / (Real.log n) ^ 2 := by
    intro n D hn hD
    have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl : 0 < Real.log n := Real.log_pos h1
    rw [sq]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hl hl)
      (mul_le_mul_of_nonneg_left (by linarith) hl.le)
  intro segs
  induction segs with
  | nil =>
    intro a D h n hn
    obtain ⟨ha, hD, hb⟩ := h
    exact le_trans (hb n hn) (by linarith [key n D (le_trans ha hn) hD.le])
  | cons p rest ih =>
    intro a D h n hn
    obtain ⟨a', D'⟩ := p
    obtain ⟨ha, hD, haa, hb, hrest⟩ := h
    rcases lt_or_ge n a' with hlt | hge
    · exact le_trans (hb n hn hlt) (by linarith [key n D (le_trans ha hn) hD.le])
    · exact ih a' D' hrest n hge

/-- The Klyve part of the Abel sum past `a`:
`∑_{k ∈ [a, Y)} (π(k) - 2 √k)(1/k - 1/(k+1)) ≤ rvTailCF C a D segs` for every `Y ≥ a`. -/
theorem rvTail_sum_le {C : ℝ} (hC : 0 ≤ C) :
    ∀ (segs : List (ℕ × ℝ)) (a : ℕ) (D : ℝ), RvTailValid C a D segs → ∀ Y, a ≤ Y →
      ∑ k ∈ Ico a Y, ((sgCount k : ℝ) - 2 * Real.sqrt k) *
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ rvTailCF C a D segs := by
  -- termwise: the bound with `D` on `[a, b)` gives the Klyve integral on `[a, b]`
  have seg : ∀ (a b : ℕ) (D : ℝ), 8 ≤ a → a ≤ b → 0 < D →
      (∀ n, a ≤ n → n < b →
        (sgCount n : ℝ) ≤ C * n / (Real.log n * (D + Real.log n)) + 2 * Real.sqrt n) →
      ∑ k ∈ Ico a b, ((sgCount k : ℝ) - 2 * Real.sqrt k) *
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
        C / D * Real.log (Real.log b * (Real.log a + D) / (Real.log a * (Real.log b + D))) := by
    intro a b D ha hab hD hb
    rw [← integral_klyve_const ha hab hD]
    refine le_trans ?_ (klyve_discrete_sum_le_integral ha hab hC hD.le)
    refine sum_le_sum (fun k hk => ?_)
    have hak := (mem_Ico.mp hk).1
    refine mul_le_mul_of_nonneg_right ?_ (inv_sub_inv_succ_nonneg (by omega))
    linarith [hb k hak (mem_Ico.mp hk).2]
  intro segs
  induction segs with
  | nil =>
    intro a D h Y hY
    obtain ⟨ha, hD, hb⟩ := h
    have h1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
    refine le_trans (seg a Y D ha hY hD (fun n hn _ => hb n hn)) ?_
    simp only [rvTailCF]
    have ht := klyve_segment_le_tail h1 (Nat.cast_le.mpr hY : (a : ℝ) ≤ (Y : ℝ)) hD
    have e1 : C / D * Real.log (Real.log Y * (Real.log a + D) / (Real.log a * (Real.log Y + D))) =
        C * ((1 / D) *
          Real.log (Real.log Y * (Real.log a + D) / (Real.log a * (Real.log Y + D)))) := by ring
    have e2 : C / D * Real.log ((Real.log a + D) / Real.log a) =
        C * ((1 / D) * Real.log ((Real.log a + D) / Real.log a)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left ht hC
  | cons p rest ih =>
    intro a D h Y hY
    obtain ⟨a', D'⟩ := p
    obtain ⟨ha, hD, haa, hb, hrest⟩ := h
    simp only [rvTailCF]
    rcases le_or_gt Y a' with hYa | hYa
    · -- `Y ≤ a'`: the partial integral is below the whole segment's
      have hsum := seg a Y D ha hY hD (fun n hn hnY => hb n hn (lt_of_lt_of_le hnY hYa))
      have hfull : C / D * Real.log (Real.log Y * (Real.log a + D) /
            (Real.log a * (Real.log Y + D))) ≤
          C / D * Real.log (Real.log a' * (Real.log a + D) / (Real.log a * (Real.log a' + D))) := by
        rw [← integral_klyve_const ha hY hD, ← integral_klyve_const ha haa hD]
        have hint : ∀ u v : ℝ, (a : ℝ) ≤ u → u ≤ v → IntervalIntegrable
            (fun t : ℝ => C / (t * Real.log t * (D + Real.log t))) MeasureTheory.volume u v := by
          intro u v hu huv
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le huv]
          have h8 : (8 : ℝ) ≤ a := by exact_mod_cast ha
          have hlogC : ContinuousOn Real.log (Set.Icc u v) :=
            Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
          refine ContinuousOn.div continuousOn_const
            ((continuousOn_id.mul hlogC).mul (continuousOn_const.add hlogC)) ?_
          intro t ht
          have ht1 : (1 : ℝ) < t := by linarith [ht.1]
          have hlp : 0 < Real.log t := Real.log_pos ht1
          exact mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith [ht.1])) (ne_of_gt hlp))
            (ne_of_gt (by linarith))
        have hYa' : (Y : ℝ) ≤ a' := by exact_mod_cast hYa
        have haY : (a : ℝ) ≤ Y := by exact_mod_cast hY
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint a Y le_rfl haY)
          (hint Y a' haY hYa')]
        have hnn : 0 ≤ ∫ t in (Y : ℝ)..(a' : ℝ), C / (t * Real.log t * (D + Real.log t)) := by
          refine intervalIntegral.integral_nonneg hYa' (fun t ht => ?_)
          have h8 : (8 : ℝ) ≤ a := by exact_mod_cast ha
          have ht1 : (1 : ℝ) < t := by linarith [ht.1]
          have hlp : 0 < Real.log t := Real.log_pos ht1
          have : 0 < t * Real.log t * (D + Real.log t) := by
            have : 0 < t := by linarith
            have : 0 < D + Real.log t := by linarith
            positivity
          exact div_nonneg hC this.le
        linarith
      have hrest_nn := rvTailCF_nonneg hC rest a' D' hrest
      linarith
    · -- `Y > a'`: split at `a'`
      rw [← sum_Ico_consecutive _ haa hYa.le]
      have h1 := seg a a' D ha haa hD hb
      have h2 := ih a' D' hrest Y hYa.le
      linarith

/-- `∑_{k ∈ [a, Y)} 2 √k (1/k - 1/(k+1)) ≤ 4 / √a - 4 / √Y` (`0 < a ≤ Y`). -/
theorem sqrt_abel_le {a Y : ℕ} (ha : 0 < a) (haY : a ≤ Y) :
    ∑ k ∈ Ico a Y, (2 * Real.sqrt k) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      4 / Real.sqrt a - 4 / Real.sqrt Y := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  rw [← integral_two_sqrt_div_sq hapos (by exact_mod_cast haY)]
  induction Y, haY using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [sum_Ico_succ_top ham]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hint_s : ∀ u v : ℝ, 0 < u → u ≤ v →
        IntervalIntegrable (fun t : ℝ => (2 * Real.sqrt t) / t ^ 2) MeasureTheory.volume u v := by
      intro u v hu huv
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le huv]
      refine ContinuousOn.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        (continuousOn_pow 2) ?_
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hu ht.1))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_s (a : ℝ) (m : ℝ) hapos (by exact_mod_cast ham))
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

/-- The limit step: a bound `S(Y) ≤ U + C / (log Y)^2` for every `Y ≥ X ≥ 2` gives
summability and `S_{2,1} ≤ U`. -/
theorem summable_and_le_of_eventual {X : ℕ} {U C : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C)
    (h : ∀ Y, X ≤ Y → sgSumR Y ≤ U + C / (Real.log Y) ^ 2) :
    Summable sgTerm ∧ S21 ≤ U := by
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hsum : Summable sgTerm := by
    refine sg_summable_of_bounded X (U + C / (Real.log (X : ℝ)) ^ 2) ?_
    intro Y hXY
    have h1 := h Y hXY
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
    have hsq_top : Filter.Tendsto (fun Y : ℕ => (Real.log (Y : ℝ)) ^ 2) Filter.atTop
        Filter.atTop :=
      (Filter.Tendsto.atTop_mul_atTop₀ hlog_top hlog_top).congr (fun Y => (sq _).symm)
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul C (tendsto_inv_atTop_zero.comp hsq_top)
  rw [add_zero] at htend_err
  exact le_of_tendsto_of_tendsto htend_sg htend_err
    (Filter.eventually_atTop.mpr ⟨X, fun Y hXY => h Y hXY⟩)

/-- The whole tail: pieces on `[X, T)` worth at most `Pv`, then the Riesel–Vaughan segments
from `T` on. Then `S_{2,1}` converges and
`S_{2,1} - S(X) ≤ Pv + rvTailCF C T D segs - π(X) / T + 4 / √T`. -/
theorem S21_sub_le_of_tail {X T : ℕ} (_hX : 1 ≤ X) (hXT : X ≤ T) {C D Pv : ℝ}
    {segs : List (ℕ × ℝ)} (hC : 0 ≤ C) (hvalid : RvTailValid C T D segs)
    (hpieces : ∑ k ∈ Ico X T, ((sgCount k : ℝ) - (sgCount X : ℝ)) *
      (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ Pv) :
    Summable sgTerm ∧
      S21 - sgSumR X ≤ Pv + rvTailCF C T D segs - (sgCount X : ℝ) / T + 4 / Real.sqrt T := by
  have hT8 : 8 ≤ T := by
    cases segs with
    | nil =>
      obtain ⟨h8, -⟩ := hvalid
      exact h8
    | cons p rest =>
      obtain ⟨a', D'⟩ := p
      obtain ⟨h8, -⟩ := hvalid
      exact h8
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hbound : ∀ Y, T ≤ Y → sgSumR Y ≤
      (sgSumR X + (Pv + rvTailCF C T D segs - (sgCount X : ℝ) / T + 4 / Real.sqrt T)) +
        C / (Real.log Y) ^ 2 := by
    intro Y hTY
    have hY8 : (8 : ℝ) ≤ Y := by exact_mod_cast le_trans hT8 hTY
    have hYpos : (0 : ℝ) < Y := by linarith
    have hlY : Real.log (Y : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have habel := abel_shifted_reciprocal_sum_identity (le_trans hXT hTY)
    rw [← sum_Ico_consecutive _ hXT hTY] at habel
    -- the part past `T`
    have hpast : ∑ k ∈ Ico T Y, ((sgCount k : ℝ) - (sgCount X : ℝ)) *
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Ico T Y, ((sgCount k : ℝ) - 2 * Real.sqrt k) *
            (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) +
          ∑ k ∈ Ico T Y, (2 * Real.sqrt k) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) -
          (sgCount X : ℝ) * (1 / (T : ℝ) - 1 / (Y : ℝ)) := by
      rw [← sum_Ico_inv_sub_inv hTY, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      ring
    have hcf := rvTail_sum_le hC segs T D hvalid Y hTY
    have hsq := sqrt_abel_le (show 0 < T by omega) hTY
    have hpt := rvValid_point hC segs T D hvalid Y hTY
    have hpiY : (sgCount Y : ℝ) / Y ≤ C / (Real.log Y) ^ 2 + 2 / Real.sqrt Y := by
      have hsqrt_div : (2 * Real.sqrt (Y : ℝ)) / (Y : ℝ) = 2 / Real.sqrt (Y : ℝ) := by
        have hspos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYpos
        have hsq' : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hYpos)
        field_simp
        linarith
      calc (sgCount Y : ℝ) / Y ≤ (C * Y / (Real.log Y) ^ 2 + 2 * Real.sqrt Y) / Y :=
            div_le_div_of_nonneg_right hpt hYpos.le
        _ = C / (Real.log Y) ^ 2 + (2 * Real.sqrt Y) / Y := by
            field_simp
        _ = C / (Real.log Y) ^ 2 + 2 / Real.sqrt Y := by rw [hsqrt_div]
    have hexp : (sgCount X : ℝ) * (1 / (T : ℝ) - 1 / (Y : ℝ)) =
        (sgCount X : ℝ) / T - (sgCount X : ℝ) / Y := by ring
    have hsqY : 0 ≤ 2 / Real.sqrt (Y : ℝ) := by positivity
    have h42 : (4 : ℝ) / Real.sqrt (Y : ℝ) = 2 * (2 / Real.sqrt (Y : ℝ)) := by ring
    have hdiv : ((sgCount Y : ℝ) - (sgCount X : ℝ)) / Y =
        (sgCount Y : ℝ) / Y - (sgCount X : ℝ) / Y := by ring
    rw [hpast, hdiv] at habel
    linarith
  have hT2 : 2 ≤ T := by omega
  obtain ⟨hsum, hle⟩ := summable_and_le_of_eventual hT2 hC hbound
  exact ⟨hsum, by linarith⟩

/-! ### 7. Cut points `⌈e^s⌉` -/

/-- The cut point `⌈e^s⌉`. -/
noncomputable def ceilExp (s : ℝ) : ℕ := ⌈Real.exp s⌉₊

/-- `s ≤ log ⌈e^s⌉`. -/
theorem le_log_ceilExp (s : ℝ) : s ≤ Real.log (ceilExp s) := by
  have h := Nat.le_ceil (Real.exp s)
  have := Real.log_le_log (Real.exp_pos s) h
  rwa [Real.log_exp] at this

/-- `⌈e^s⌉` grows with `s`. -/
theorem ceilExp_mono {s t : ℝ} (h : s ≤ t) : ceilExp s ≤ ceilExp t :=
  Nat.ceil_mono (Real.exp_le_exp.mpr h)

/-- `10^10 ≤ e^24`. -/
theorem ten_pow_ten_le_exp_24 : (10 : ℝ) ^ 10 ≤ Real.exp 24 := by
  have he := Real.exp_one_gt_d9
  have h24 : Real.exp 24 = Real.exp 1 ^ 24 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h24]
  calc (10 : ℝ) ^ 10 ≤ (2.7182818283 : ℝ) ^ 24 := by norm_num
    _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) he.le 24

/-- `log ⌈e^s⌉ ≤ s + 10^-10` for `s ≥ 24`. -/
theorem log_ceilExp_le {s : ℝ} (hs : 24 ≤ s) :
    Real.log (ceilExp s) ≤ s + 1 / 10 ^ 10 := by
  have hepos := Real.exp_pos s
  have hN : ((ceilExp s : ℕ) : ℝ) < Real.exp s + 1 := Nat.ceil_lt_add_one hepos.le
  have hNpos : (0 : ℝ) < (ceilExp s : ℕ) :=
    lt_of_lt_of_le hepos (Nat.le_ceil (Real.exp s))
  have h1 := Real.log_le_sub_one_of_pos (div_pos hNpos hepos)
  rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hepos), Real.log_exp] at h1
  have h2 : ((ceilExp s : ℕ) : ℝ) / Real.exp s - 1 < 1 / Real.exp s := by
    rw [div_sub_one (ne_of_gt hepos), div_lt_div_iff_of_pos_right hepos]
    linarith
  have h3 : 1 / Real.exp s ≤ 1 / 10 ^ 10 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact le_trans ten_pow_ten_le_exp_24 (Real.exp_le_exp.mpr hs)
  linarith

/-- `expLo s ≤ e^s` for `s ≥ 0`. -/
theorem expLo_le_exp {s : ℚ} (hs : 0 ≤ s) : ((TailCert.expLo s : ℚ) : ℝ) ≤ Real.exp s := by
  have he := Real.exp_one_gt_d9
  have hfl : ((⌊s⌋₊ : ℕ) : ℚ) ≤ s := Nat.floor_le hs
  have hflR : ((⌊s⌋₊ : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hfl
  have hc : ((TailCert.expLo s : ℚ) : ℝ) =
      ((TailCert.eLo : ℚ) : ℝ) ^ ⌊s⌋₊ * (1 + ((s : ℝ) - ((⌊s⌋₊ : ℕ) : ℝ))) := by
    simp only [TailCert.expLo]
    push_cast
    try ring
  have heLo : ((TailCert.eLo : ℚ) : ℝ) ≤ Real.exp 1 := by
    have : ((TailCert.eLo : ℚ) : ℝ) = 2.7182818283 := by norm_num [TailCert.eLo]
    rw [this]
    exact he.le
  have heLo0 : (0 : ℝ) ≤ ((TailCert.eLo : ℚ) : ℝ) := by norm_num [TailCert.eLo]
  have hsplit : Real.exp s = Real.exp 1 ^ ⌊s⌋₊ * Real.exp ((s : ℝ) - ((⌊s⌋₊ : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hc, hsplit]
  refine mul_le_mul (pow_le_pow_left₀ heLo0 heLo _) ?_ (by linarith) (by positivity)
  linarith [Real.add_one_le_exp ((s : ℝ) - ((⌊s⌋₊ : ℕ) : ℝ))]

end SophieGermainBrun
