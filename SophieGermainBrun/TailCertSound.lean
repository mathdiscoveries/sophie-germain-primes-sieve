module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.TailAnalytic

import Mathlib.Tactic

/-!
# Soundness of the rational tail certificates

Every Boolean check of `TailCert.lean` is given its real-number meaning here:

* `piece_sound`: a piece passing `pieceOK` contributes at most `pieceVal` to the shifted Abel
  sum `∑ (π(k) - π(10^14)) (1/k - 1/(k+1))`, given `KlyveSieveSegmentsHyp` (and
  `PlattTrudgianHypH` when the piece uses hypothesis H);
* `checkPieces_sound`: a list of pieces passing `checkPieces` contributes at most
  `sumPieces`;
* `rvTailCF_le_Q`, `rvTailValid_of_ok`: a segment list passing `rvTailOK` gives a valid
  multi-segment tail whose closed form is at most `rvTailQ`;
* `rvRegion_sound`, `hRegion_sound`: region III past `T`, with Riesel–Vaughan rows or under
  hypothesis H.
-/

@[expose] public section

namespace SophieGermainBrun

open Finset TailCert

/-! ### Rational helpers -/

/-- `q ≤ cil q d` for `d > 0`. -/
theorem le_cil (q : ℚ) {d : ℕ} (hd : 0 < d) : q ≤ cil q d := by
  unfold cil
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hdQ]
  exact Int.le_ceil (q * d)

/-- A positive 3-smooth decomposition certifies `1 ≤ v`. -/
theorem one_le_of_smoothOK {v α β un : ℕ} (h : smoothOK v α β un = true) : 1 ≤ v := by
  simp only [smoothOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have : 0 < 2 ^ α * 3 ^ β := by positivity
  omega

/-- The real lower value `lam ≤ log v` from a 3-smooth certificate and `lam ≤ smoothLog`. -/
theorem le_log_of_smooth {v α β un : ℕ} {lam : ℚ} (h : smoothOK v α β un = true)
    (hl : lam ≤ smoothLog α β un) : (lam : ℝ) ≤ Real.log v :=
  le_trans (by exact_mod_cast hl) (smoothLog_le_log h)

/-! ### One piece -/

/-- What `tangentOK` certifies. -/
theorem tangentOK_spec {c : PieceCert} (h : tangentOK c = true) :
    smoothOK c.ya c.aa c.ba c.ua = true ∧ lamA c ≤ smoothLog c.aa c.ba c.ua ∧
      smoothOK c.m c.am c.bm c.um = true ∧ lamM c ≤ smoothLog c.am c.bm c.um ∧
      24 ≤ lamM c ∧ 1 ≤ c.r ∧ 0 ≤ Ap c ∧ 24 ≤ lamA c ∧ 0 ≤ Bval c ∧
      ((c.mode = 1 ∧ rowOK c = true) ∨ (c.mode = 2 ∧ hOK c = true)) := by
  simp only [tangentOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  tauto

/-- What `pieceOK` certifies. -/
theorem pieceOK_spec {allowH : Bool} {c : PieceCert} {yb : ℕ} (h : pieceOK allowH c yb = true) :
    c.ya < yb ∧ vUp c yb < 1 / 4 ∧
      ((c.mode = 0 ∧ c.ya = 0) ∨ (tangentOK c = true ∧ (allowH = true ∨ c.mode ≠ 2))) := by
  simp only [pieceOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  tauto

/-- `Ap` at a tangent piece. -/
theorem Ap_cast {c : PieceCert} (h : c.mode ≠ 0) :
    ((Ap c : ℚ) : ℝ) = (cRV : ℝ) * AhatR (lamM c) (Bval c) + 1 / (c.r : ℝ) := by
  simp only [Ap, ite_eq_right h]
  push_cast
  rw [Ahat_cast]

/-- `Kp` at a tangent piece. -/
theorem Kp_cast {c : PieceCert} (h : c.mode ≠ 0) :
    ((Kp c : ℚ) : ℝ) = (cRV : ℝ) * c.m * KhatR (lamM c) (Bval c) + c.r := by
  simp only [Kp, ite_eq_right h]
  push_cast
  rw [Khat_cast]

/-- `0 ≤ 16 c₂`. -/
theorem cRV_nonneg : (0 : ℝ) ≤ (cRV : ℝ) := by
  norm_num [cRV, c2Up]

/-- The count bound on a tangent piece: for `y ≥ ya`,
`π(10^14 + y) - π(10^14) ≤ A' y + K'`. -/
theorem tangent_count_le {allowH : Bool} {c : PieceCert} (hK : KlyveSieveSegmentsHyp)
    (hH : allowH = true → PlattTrudgianHypH) (ht : tangentOK c = true)
    (hmode : allowH = true ∨ c.mode ≠ 2) {y : ℕ} (hy : c.ya ≤ y) :
    (sgCount (X0 + y) : ℝ) - (sgCount X0 : ℝ) ≤ ((Ap c : ℚ) : ℝ) * y + ((Kp c : ℚ) : ℝ) := by
  obtain ⟨hsa, hla, hsm, hlm, hlm24, hr, -, hla24, hB0, hmodes⟩ := tangentOK_spec ht
  have hya1 := one_le_of_smoothOK hsa
  have hm1 := one_le_of_smoothOK hsm
  have hyaR : (0 : ℝ) < c.ya := by exact_mod_cast (show 0 < c.ya by omega)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hm0 : (0 : ℝ) < c.m := by exact_mod_cast (show 0 < c.m by omega)
  have hlogya : ((lamA c : ℚ) : ℝ) ≤ Real.log c.ya := le_log_of_smooth hsa hla
  have hlogy : ((lamA c : ℚ) : ℝ) ≤ Real.log y :=
    le_trans hlogya (Real.log_le_log hyaR (by exact_mod_cast hy))
  have hla24R : (24 : ℝ) ≤ ((lamA c : ℚ) : ℝ) := by exact_mod_cast hla24
  have hy24 : (24 : ℝ) ≤ Real.log y := le_trans hla24R hlogy
  have hlogm : ((lamM c : ℚ) : ℝ) ≤ Real.log c.m := le_log_of_smooth hsm hlm
  have hlm24R : (24 : ℝ) ≤ ((lamM c : ℚ) : ℝ) := by exact_mod_cast hlm24
  have hB0R : (0 : ℝ) ≤ ((Bval c : ℚ) : ℝ) := by exact_mod_cast hB0
  have hmode0 : c.mode ≠ 0 := by
    rcases hmodes with ⟨h1, -⟩ | ⟨h2, -⟩ <;> omega
  -- the sieve bound with the constant `Bval c`
  have hsieve : (sgCount (X0 + y) : ℝ) - (sgCount X0 : ℝ) ≤
      (cRV : ℝ) * phiB ((Bval c : ℚ) : ℝ) y + 2 * Real.sqrt y := by
    rcases hmodes with ⟨h1, hrow⟩ | ⟨h2, hh⟩
    · simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
      obtain ⟨hlt, hLle⟩ := hrow
      have hmem : rvRowsQ.getD c.row (0, 0) ∈ rvRowsQ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hLR : ((rvRowsQ.getD c.row (0, 0)).1 : ℝ) ≤ Real.log y := by
        have : (((rvRowsQ.getD c.row (0, 0)).1 : ℚ) : ℝ) ≤ ((lamA c : ℚ) : ℝ) := by
          exact_mod_cast hLle
        push_cast at this
        linarith
      have hb := hK.interval_bound (rvRowsQ.getD c.row (0, 0)).1 (rvRowsQ.getD c.row (0, 0)).2
        (by rw [Prod.mk.eta]; exact hmem) X0 y hLR
      have hBv : Bval c = (rvRowsQ.getD c.row (0, 0)).2 := by
        simp only [Bval, rowB, ite_eq_right (show ¬ c.mode = 2 by omega)]
      rw [hBv]
      unfold phiB
      rw [mul_div_assoc] at hb
      exact hb
    · have hallow : allowH = true := by
        rcases hmode with h | h
        · exact h
        · exact absurd h2 h
      have hPT := (hH hallow).interval_bound X0 y hy24
      simp only [hOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
      obtain ⟨-, hp5, hp5v, hp2, hp2v, hbn, -⟩ := hh
      have hla0 : 0 < lamA c := by linarith
      have hF : ((FloQ (lamA c) (lamA c) c.p5 c.p2 : ℚ) : ℝ) ≤ ptF y :=
        FloQ_le_ptF hp5 hp5v hp2 hp2v (by exact_mod_cast hy) hla0 hla0 hlogy hlogy
      have hBv : Bval c = (c.bn : ℚ) / 10 ^ 12 := by
        simp only [Bval, ite_eq_left h2]
      have hBF : ((Bval c : ℚ) : ℝ) ≤ ptF y := by
        rw [hBv]
        exact le_trans (by exact_mod_cast hbn) hF
      have hlogy0 : 0 < Real.log y := by linarith
      have hanti := phiB_anti_B hB0R hBF hlogy0 hy0.le
      have hcr := cRV_nonneg
      unfold phiB at hanti ⊢
      rw [mul_div_assoc] at hPT
      linarith [mul_le_mul_of_nonneg_left hanti hcr]
  have haff := phiB_le_affine hB0R hlm24R hlogm hm0 hy0 hy24
  have hrR : (0 : ℝ) < c.r := by exact_mod_cast (show 0 < c.r by omega)
  have hsq := two_sqrt_le hy0.le hrR
  rw [Ap_cast hmode0, Kp_cast hmode0]
  have hcr := cRV_nonneg
  have h1 := mul_le_mul_of_nonneg_left haff hcr
  have e : ((cRV : ℝ) * AhatR (lamM c) (Bval c) + 1 / (c.r : ℝ)) * y +
      ((cRV : ℝ) * c.m * KhatR (lamM c) (Bval c) + c.r) =
      (cRV : ℝ) * (AhatR (lamM c) (Bval c) * y + c.m * KhatR (lamM c) (Bval c)) +
        (y / c.r + c.r) := by ring
  rw [e]
  linarith

/-- The count bound on any piece passing `pieceOK`, and `A' ≥ 0`. -/
theorem piece_count_le {allowH : Bool} {c : PieceCert} {yb : ℕ} (hK : KlyveSieveSegmentsHyp)
    (hH : allowH = true → PlattTrudgianHypH) (hok : pieceOK allowH c yb = true) :
    0 ≤ ((Ap c : ℚ) : ℝ) ∧ ∀ y : ℕ, c.ya ≤ y →
      (sgCount (X0 + y) : ℝ) - (sgCount X0 : ℝ) ≤ ((Ap c : ℚ) : ℝ) * y + ((Kp c : ℚ) : ℝ) := by
  obtain ⟨-, -, hcase⟩ := pieceOK_spec hok
  rcases hcase with ⟨h0, -⟩ | ⟨ht, hmode⟩
  · have hA : Ap c = 1 := by simp only [Ap, ite_eq_left h0]
    have hKp : Kp c = 0 := by simp only [Kp, ite_eq_left h0]
    refine ⟨by rw [hA]; norm_num, fun y _ => ?_⟩
    rw [hA, hKp]
    have := sgCount_sub_le (show X0 ≤ X0 + y by omega)
    push_cast at this ⊢
    linarith
  · obtain ⟨-, -, -, -, -, -, hAp, -⟩ := tangentOK_spec ht
    exact ⟨by exact_mod_cast hAp, fun y hy => tangent_count_le hK hH ht hmode hy⟩

/-- One piece passing `pieceOK` contributes at most `pieceVal`. -/
theorem piece_sound {allowH : Bool} {c : PieceCert} {yb : ℕ} (hK : KlyveSieveSegmentsHyp)
    (hH : allowH = true → PlattTrudgianHypH) (hok : pieceOK allowH c yb = true) :
    ∑ k ∈ Ico (X0 + c.ya) (X0 + yb), ((sgCount k : ℝ) - (sgCount X0 : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      ((pieceVal c yb : ℚ) : ℝ) := by
  obtain ⟨hlt, hv, -⟩ := pieceOK_spec hok
  obtain ⟨hA, hcount⟩ := piece_count_le hK hH hok
  have hX0 : 1 ≤ X0 := by unfold X0; norm_num
  have hab : X0 + c.ya ≤ X0 + yb := by omega
  have hsum := piece_abel_le (X := X0) (by omega) hab hA (K := ((Kp c : ℚ) : ℝ)) (fun k hak hkb => by
    have hk := hcount (k - X0) (by omega)
    have e : X0 + (k - X0) = k := by omega
    rw [e] at hk
    have hkR : ((k - X0 : ℕ) : ℝ) = (k : ℝ) - X0 := by
      rw [Nat.cast_sub (by omega)]
    rw [hkR] at hk
    exact hk)
  refine le_trans hsum ?_
  -- `log b - log a ≤ logUp (vUp c yb)`
  have haR : (0 : ℝ) < ((X0 + c.ya : ℕ) : ℝ) := by exact_mod_cast (show 0 < X0 + c.ya by omega)
  have hden : (X0 : ℝ) + c.ya ≠ 0 := by
    have := haR
    push_cast at this
    exact ne_of_gt this
  have hbR : (0 : ℝ) < ((X0 + yb : ℕ) : ℝ) := by exact_mod_cast (show 0 < X0 + yb by omega)
  have hq0 : (0 : ℚ) ≤ ((yb : ℚ) - c.ya) / ((X0 : ℚ) + c.ya) := by
    have : (c.ya : ℚ) ≤ yb := by exact_mod_cast hlt.le
    apply div_nonneg (by linarith) (by positivity)
  have hqv : ((yb : ℚ) - c.ya) / ((X0 : ℚ) + c.ya) ≤ vUp c yb := le_cil _ (by positivity)
  have hv0 : 0 ≤ vUp c yb := le_trans hq0 hqv
  have hlog : Real.log ((X0 + yb : ℕ) : ℝ) - Real.log ((X0 + c.ya : ℕ) : ℝ) ≤
      ((logUp (vUp c yb) : ℚ) : ℝ) := by
    rw [← Real.log_div (ne_of_gt hbR) (ne_of_gt haR)]
    refine le_trans (Real.log_le_log (div_pos hbR haR) ?_) (log_le_logUp hv0 (by linarith))
    have hqvR : ((((yb : ℚ) - c.ya) / ((X0 : ℚ) + c.ya) : ℚ) : ℝ) ≤ ((vUp c yb : ℚ) : ℝ) := by
      exact_mod_cast hqv
    push_cast at hqvR ⊢
    have e : ((X0 : ℝ) + yb) / ((X0 : ℝ) + c.ya) = 1 + ((yb : ℝ) - c.ya) / ((X0 : ℝ) + c.ya) := by
      field_simp
      ring
    rw [e]
    linarith
  have hval := le_cil ((Kp c - Ap c * X0) * (1 / ((X0 : ℚ) + c.ya) - 1 / ((X0 : ℚ) + yb)) +
    Ap c * logUp (vUp c yb)) (d := 10 ^ 25) (by positivity)
  have hvalR : (((Kp c - Ap c * X0) * (1 / ((X0 : ℚ) + c.ya) - 1 / ((X0 : ℚ) + yb)) +
      Ap c * logUp (vUp c yb) : ℚ) : ℝ) ≤ ((pieceVal c yb : ℚ) : ℝ) := by
    unfold pieceVal
    exact_mod_cast hval
  have := mul_le_mul_of_nonneg_left hlog hA
  push_cast at hvalR this ⊢
  linarith

/-- `nextYa ps yEnd ≤ yEnd` and the sum over the covered range is at most `sumPieces`. -/
theorem checkPieces_sound {allowH : Bool} (hK : KlyveSieveSegmentsHyp)
    (hH : allowH = true → PlattTrudgianHypH) :
    ∀ (ps : List PieceCert) (yEnd : ℕ), checkPieces allowH ps yEnd = true →
      nextYa ps yEnd ≤ yEnd ∧
        ∑ k ∈ Ico (X0 + nextYa ps yEnd) (X0 + yEnd),
            ((sgCount k : ℝ) - (sgCount X0 : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ ((sumPieces ps yEnd : ℚ) : ℝ)
  | [], yEnd, _ => by simp [nextYa, sumPieces]
  | c :: rest, yEnd, h => by
    simp only [checkPieces, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hle, hsum⟩ := checkPieces_sound hK hH rest yEnd hrest
    have hlt := (pieceOK_spec hc).1
    have hpiece := piece_sound hK hH hc
    have hnext : nextYa (c :: rest) yEnd = c.ya := rfl
    rw [hnext]
    refine ⟨by omega, ?_⟩
    rw [← sum_Ico_consecutive _ (show X0 + c.ya ≤ X0 + nextYa rest yEnd by omega)
      (show X0 + nextYa rest yEnd ≤ X0 + yEnd by omega)]
    simp only [sumPieces, Rat.cast_add]
    exact add_le_add hpiece hsum

/-! ### Region III -/

/-- The real segments behind a rational segment list: cut points `⌈e^s⌉`. -/
noncomputable def cutSegs (segs : List (ℚ × ℚ)) : List (ℕ × ℝ) :=
  segs.map (fun p => (ceilExp p.1, ((p.2 : ℚ) : ℝ)))

/-- `log b (log a + D) / (log a (log b + D))` grows as `log a` falls and `log b` grows. -/
theorem klyve_ratio_le {lo x x' s D : ℝ} (hlo : 0 < lo) (hlx : lo ≤ x) (hx' : 0 < x')
    (hxs : x' ≤ s) (hD : 0 < D) :
    x' * (x + D) / (x * (x' + D)) ≤ s * (lo + D) / (lo * (s + D)) := by
  have hx : 0 < x := lt_of_lt_of_le hlo hlx
  have hs : 0 < s := lt_of_lt_of_le hx' hxs
  rw [div_le_div_iff₀ (mul_pos hx (by linarith)) (mul_pos hlo (by linarith))]
  have key : s * (lo + D) * (x * (x' + D)) - x' * (x + D) * (lo * (s + D)) =
      D * (x * lo * (s - x') + x' * s * (x - lo) + D * (x * s - lo * x')) := by ring
  have h1 : lo * x' ≤ x * s := mul_le_mul hlx hxs hx'.le hx.le
  have h2 : 0 ≤ D * (x * lo * (s - x') + x' * s * (x - lo) + D * (x * s - lo * x')) := by
    apply mul_nonneg hD.le
    have := mul_nonneg (mul_nonneg hx.le hlo.le) (sub_nonneg.mpr hxs)
    have := mul_nonneg (mul_nonneg hx'.le hs.le) (sub_nonneg.mpr hlx)
    have := mul_nonneg hD.le (sub_nonneg.mpr h1)
    linarith
  linarith

/-- The closed forms are below their rational upper values. -/
theorem rvTailCF_le_Q {C : ℚ} (hC : 0 ≤ C) :
    ∀ (segs : List (ℚ × ℚ)) (lo D : ℚ) (a : ℕ), rvTailOK lo D segs = true →
      (lo : ℝ) ≤ Real.log a →
      rvTailCF (C : ℝ) a (D : ℝ) (cutSegs segs) ≤ ((rvTailQ C lo D segs : ℚ) : ℝ)
  | [], lo, D, a, h, ha => by
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨h24, hD, hu0, hu1⟩ := h
    have hloR : (0 : ℝ) < lo := by
      have : (24 : ℝ) ≤ lo := by exact_mod_cast h24
      linarith
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hla : 0 < Real.log a := lt_of_lt_of_le hloR ha
    simp only [cutSegs, List.map_nil, rvTailCF, rvTailQ]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by exact_mod_cast hC) hDR.le)
    refine le_trans (Real.log_le_log (div_pos (by linarith) hla) ?_)
      (log_le_logUp hu0 (by linarith))
    have e : (((tailU lo D : ℚ) : ℝ)) = ((lo : ℝ) + D) / lo - 1 := by
      simp only [tailU]
      push_cast
      try ring
    rw [e]
    have : (Real.log a + D) / Real.log a ≤ ((lo : ℝ) + D) / lo := by
      rw [div_le_div_iff₀ hla hloR]
      nlinarith [mul_le_mul_of_nonneg_left ha hDR.le]
    linarith
  | (s, D') :: rest, lo, D, a, h, ha => by
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨h24, hD, hls, hu0, hu1, hrest⟩ := h
    have h24R : (24 : ℝ) ≤ lo := by exact_mod_cast h24
    have hloR : (0 : ℝ) < lo := by linarith
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hlsR : (lo : ℝ) ≤ s := by exact_mod_cast hls
    have hs24 : (24 : ℝ) ≤ s := le_trans h24R hlsR
    have hla : 0 < Real.log a := lt_of_lt_of_le hloR ha
    have hb1 := le_log_ceilExp (s : ℝ)
    have hb2 := log_ceilExp_le hs24
    have hlb : 0 < Real.log (ceilExp s) := by linarith
    have ih := rvTailCF_le_Q hC rest s D' (ceilExp s) hrest hb1
    simp only [cutSegs, List.map_cons, rvTailCF, rvTailQ] at ih ⊢
    push_cast
    have hterm : Real.log (Real.log (ceilExp s) * (Real.log a + D) /
          (Real.log a * (Real.log (ceilExp s) + D))) ≤ ((logUp (segU lo D s) : ℚ) : ℝ) := by
      refine le_trans (Real.log_le_log (div_pos (mul_pos hlb (by linarith))
        (mul_pos hla (by linarith))) ?_) (log_le_logUp hu0 (by linarith))
      have hr := klyve_ratio_le hloR ha hlb hb2 hDR
      have e : ((segU lo D s : ℚ) : ℝ) = ((s : ℝ) + 1 / 10 ^ 10) * ((lo : ℝ) + D) /
          ((lo : ℝ) * ((s : ℝ) + 1 / 10 ^ 10 + D)) - 1 := by
        simp only [segU, eps10]
        push_cast
        try ring
      rw [e]
      linarith
    have hCD : (0 : ℝ) ≤ (C : ℝ) / D := div_nonneg (by exact_mod_cast hC) hDR.le
    have := mul_le_mul_of_nonneg_left hterm hCD
    linarith

/-- `rvTailOK` certifies `24 ≤ lo`. -/
theorem rvTailOK_lo {lo D : ℚ} {segs : List (ℚ × ℚ)} (h : rvTailOK lo D segs = true) :
    24 ≤ lo := by
  cases segs with
  | nil =>
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.1
  | cons q rest =>
    obtain ⟨s, D'⟩ := q
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.1

/-- `rvTailOK` puts the first segment start at or above `lo`. -/
theorem rvTailOK_head {lo D : ℚ} {segs : List (ℚ × ℚ)} (h : rvTailOK lo D segs = true) :
    ∀ p ∈ segs.head?, lo ≤ p.1 := by
  intro p hp
  cases segs with
  | nil => simp at hp
  | cons q rest =>
    obtain ⟨s, D'⟩ := q
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.2.2.1

/-- A segment list passing `rvTailOK` gives a valid multi-segment tail, given the sieve bound
with constant `D` on `[T, ∞) ∩ {log n ≥ s}` for every segment `(s, D)` that is `good`. -/
theorem rvTailValid_of_ok {C : ℝ} {T : ℕ} (good : ℚ → ℚ → Prop)
    (hb : ∀ s D, good s D → 0 < D → (24 : ℚ) ≤ s → ∀ n : ℕ, T ≤ n → (s : ℝ) ≤ Real.log n →
      (sgCount n : ℝ) ≤ C * n / (Real.log n * ((D : ℝ) + Real.log n)) + 2 * Real.sqrt n) :
    ∀ (segs : List (ℚ × ℚ)) (lo D : ℚ) (a : ℕ), rvTailOK lo D segs = true → good lo D →
      (∀ p ∈ segs, good p.1 p.2) → T ≤ a → (lo : ℝ) ≤ Real.log a →
      (∀ p ∈ segs.head?, a ≤ ceilExp p.1) → RvTailValid C a (D : ℝ) (cutSegs segs)
  | [], lo, D, a, h, hg, _, hTa, hla, _ => by
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨h24, hD, -, -⟩ := h
    have h24R : (24 : ℝ) ≤ Real.log a := le_trans (by exact_mod_cast h24) hla
    have ha8 := eight_le_of_log h24R
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    simp only [cutSegs, List.map_nil, RvTailValid]
    refine ⟨ha8, by exact_mod_cast hD, fun n hn => ?_⟩
    exact hb lo D hg hD h24 n (le_trans hTa hn)
      (le_trans hla (Real.log_le_log haR (by exact_mod_cast hn)))
  | (s, D') :: rest, lo, D, a, h, hg, hgs, hTa, hla, hfirst => by
    have hhead := rvTailOK_head h
    simp only [rvTailOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨h24, hD, hls, -, -, hrest⟩ := h
    have h24R : (24 : ℝ) ≤ Real.log a := le_trans (by exact_mod_cast h24) hla
    have ha8 := eight_le_of_log h24R
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hcut : a ≤ ceilExp s := hfirst (s, D') (by simp)
    have hnext : ∀ p ∈ rest.head?, ceilExp s ≤ ceilExp p.1 := by
      intro p hp
      exact ceilExp_mono (by exact_mod_cast rvTailOK_head hrest p hp)
    have hval := rvTailValid_of_ok good hb rest s D' (ceilExp s) hrest (hgs (s, D') (by simp))
      (fun p hp => hgs p (List.mem_cons_of_mem _ hp)) (le_trans hTa hcut)
      (le_log_ceilExp (s : ℝ)) hnext
    simp only [cutSegs, List.map_cons, RvTailValid]
    refine ⟨ha8, by exact_mod_cast hD, hcut, fun n hn _ => ?_, hval⟩
    exact hb lo D hg hD h24 n (le_trans hTa hn)
      (le_trans hla (Real.log_le_log haR (by exact_mod_cast hn)))

/-- `T ≤ ⌈e^s⌉` from `firstOK`. -/
theorem firstOK_sound {T : ℕ} {segs : List (ℚ × ℚ)} (h : firstOK T segs = true) :
    ∀ p ∈ segs.head?, T ≤ ceilExp p.1 := by
  intro p hp
  cases segs with
  | nil => simp at hp
  | cons q rest =>
    obtain ⟨s, D'⟩ := q
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    simp only [firstOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs0, hT⟩ := h
    show T ≤ ceilExp (s : ℝ)
    have hTR : (T : ℝ) ≤ ((expLo s : ℚ) : ℝ) := by exact_mod_cast hT
    have h1 := expLo_le_exp hs0
    have h2 := Nat.le_ceil (Real.exp (s : ℝ))
    have : (T : ℝ) ≤ (ceilExp (s : ℝ) : ℝ) := by
      unfold ceilExp
      linarith
    exact_mod_cast this

/-- `4 / √T ≤ 4 / rT` for `0 < rT`, `rT^2 ≤ T`. -/
theorem four_div_sqrt_le {T rT : ℕ} (hr : 0 < rT) (hrT : rT ^ 2 ≤ T) :
    4 / Real.sqrt T ≤ ((4 / (rT : ℚ) : ℚ) : ℝ) := by
  have hrR : (0 : ℝ) < rT := by exact_mod_cast hr
  have hsq : (rT : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt' hrR]
    exact_mod_cast hrT
  push_cast
  exact div_le_div_of_nonneg_left (by norm_num) hrR hsq

/-- Region III with Riesel–Vaughan rows: a valid tail from `T` whose closed form plus
`4 / √T` is at most `rvRegionVal`. -/
theorem rvRegion_sound {g : RVRegion} (hK : KlyveSieveSegmentsHyp) (h : rvRegionOK g = true) :
    ∃ (D : ℝ) (segs : List (ℕ × ℝ)), RvTailValid (cRV : ℝ) g.T D segs ∧
      rvTailCF (cRV : ℝ) g.T D segs + 4 / Real.sqrt g.T ≤ ((rvRegionVal g : ℚ) : ℝ) := by
  simp only [rvRegionOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hsm, hlam, hi0, hrow, hok, hfirst, hr, hrT⟩ := h
  have hlog : (((g.lama : ℚ) / 10 ^ 15 : ℚ) : ℝ) ≤ Real.log g.T := le_log_of_smooth hsm hlam
  have hmem : rvRowsQ.getD g.i0 (0, 0) ∈ rvRowsQ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some]
    exact List.getElem_mem hi0
  let good : ℚ → ℚ → Prop := fun s D => ∃ L : ℕ, (L, D) ∈ rvRowsQ ∧ (L : ℚ) ≤ s
  have hb : ∀ s D, good s D → 0 < D → (24 : ℚ) ≤ s → ∀ n : ℕ, g.T ≤ n →
      (s : ℝ) ≤ Real.log n →
      (sgCount n : ℝ) ≤ (cRV : ℝ) * n / (Real.log n * ((D : ℝ) + Real.log n)) +
        2 * Real.sqrt n := by
    intro s D hg _ _ n _ hsn
    obtain ⟨L, hLmem, hLs⟩ := hg
    have hLn : (L : ℝ) ≤ Real.log n := le_trans (by exact_mod_cast hLs) hsn
    have := hK.interval_bound L D hLmem 0 n hLn
    simpa [sgCount_zero] using this
  have hgood0 : good ((g.lama : ℚ) / 10 ^ 15) (rvRowsQ.getD g.i0 (0, 0)).2 :=
    ⟨(rvRowsQ.getD g.i0 (0, 0)).1, by simpa using hmem, hrow⟩
  have hgoods : ∀ p ∈ rvSegs g.i0, good p.1 p.2 := by
    intro p hp
    simp only [rvSegs, List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact ⟨r.1, by simpa using List.mem_of_mem_drop hr, le_refl _⟩
  have hvalid := rvTailValid_of_ok good hb (rvSegs g.i0) _ _ g.T hok hgood0 hgoods le_rfl hlog
    (firstOK_sound hfirst)
  refine ⟨_, _, hvalid, ?_⟩
  have hcf := rvTailCF_le_Q (C := cRV) (by norm_num [cRV, c2Up]) (rvSegs g.i0) _ _ g.T hok hlog
  have hsq := four_div_sqrt_le hr hrT
  unfold rvRegionVal
  push_cast at hsq ⊢
  linarith

/-- Region III under hypothesis H: a valid tail from `T` whose closed form plus `4 / √T` is at
most `hRegionVal`. -/
theorem hRegion_sound {g : HRegion} (hH : PlattTrudgianHypH) (h : hRegionOK g = true) :
    ∃ (D : ℝ) (segs : List (ℕ × ℝ)), RvTailValid (cRV : ℝ) g.T D segs ∧
      rvTailCF (cRV : ℝ) g.T D segs + 4 / Real.sqrt g.T ≤ ((hRegionVal g : ℚ) : ℝ) := by
  simp only [hRegionOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hsm, hlam, hp5, hp5v, hp2, hp2v, hok, hfirst, hr, hrT⟩ := h
  have hlog : ((g.lam : ℚ) : ℝ) ≤ Real.log g.T := le_log_of_smooth hsm hlam
  have hlam24 : (24 : ℚ) ≤ g.lam := rvTailOK_lo hok
  have hlam24R : (24 : ℝ) ≤ ((g.lam : ℚ) : ℝ) := by exact_mod_cast hlam24
  have hlam0 : 0 < g.lam := by linarith
  let good : ℚ → ℚ → Prop := fun s D => D = FloQ s g.lam g.p5 g.p2
  have hb : ∀ s D, good s D → 0 < D → (24 : ℚ) ≤ s → ∀ n : ℕ, g.T ≤ n →
      (s : ℝ) ≤ Real.log n →
      (sgCount n : ℝ) ≤ (cRV : ℝ) * n / (Real.log n * ((D : ℝ) + Real.log n)) +
        2 * Real.sqrt n := by
    intro s D hg hD hs24 n hTn hsn
    have hTpos : (0 : ℝ) < g.T := by
      have := one_le_of_smoothOK hsm
      exact_mod_cast (show 0 < g.T by omega)
    have hlogn : ((g.lam : ℚ) : ℝ) ≤ Real.log n :=
      le_trans hlog (Real.log_le_log hTpos (by exact_mod_cast hTn))
    have hn24 : (24 : ℝ) ≤ Real.log n := le_trans hlam24R hlogn
    have hs0 : 0 < s := by linarith
    have hF : ((FloQ s g.lam g.p5 g.p2 : ℚ) : ℝ) ≤ ptF n :=
      FloQ_le_ptF hp5 hp5v hp2 hp2v (by exact_mod_cast hTn) hs0 hlam0 hsn hlogn
    have hDR : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD.le
    have hDF : (D : ℝ) ≤ ptF n := by
      rw [hg]
      exact hF
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hTpos (by exact_mod_cast hTn)
    have hanti := phiB_anti_B hDR hDF (by linarith) hn0.le
    have hPT := hH.interval_bound 0 n hn24
    simp only [sgCount_zero, Nat.cast_zero, sub_zero, zero_add] at hPT
    have hcr := cRV_nonneg
    unfold phiB at hanti
    rw [mul_div_assoc] at hPT ⊢
    linarith [mul_le_mul_of_nonneg_left hanti hcr]
  have hgood0 : good g.lam (FloQ g.lam g.lam g.p5 g.p2) := rfl
  have hgoods : ∀ p ∈ hSegs g.lam g.p5 g.p2 g.ss, good p.1 p.2 := by
    intro p hp
    simp only [hSegs, List.mem_map] at hp
    obtain ⟨s, -, rfl⟩ := hp
    rfl
  have hvalid := rvTailValid_of_ok good hb (hSegs g.lam g.p5 g.p2 g.ss) _ _ g.T hok hgood0
    hgoods le_rfl hlog (firstOK_sound hfirst)
  refine ⟨_, _, hvalid, ?_⟩
  have hcf := rvTailCF_le_Q (C := cRV) (by norm_num [cRV, c2Up]) (hSegs g.lam g.p5 g.p2 g.ss) _ _ g.T hok
    hlog
  have hsq := four_div_sqrt_le hr hrT
  unfold hRegionVal
  push_cast at hsq ⊢
  linarith

/-- The assembled tail bound: pieces on `[10^14, T)` worth at most `Pv` and a region III
certificate worth at most `V` give `S_{2,1} - S(10^14) ≤ Pv + V - π(10^14) / T`. -/
theorem S21_sub_le_of_cert {T : ℕ} {Pv V : ℚ} (hXT : X0 ≤ T) (hcount : sgCount X0 = count14)
    (hpieces : ∑ k ∈ Ico X0 T, ((sgCount k : ℝ) - (sgCount X0 : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ ((Pv : ℚ) : ℝ))
    (hreg : ∃ (D : ℝ) (segs : List (ℕ × ℝ)), RvTailValid (cRV : ℝ) T D segs ∧
      rvTailCF (cRV : ℝ) T D segs + 4 / Real.sqrt T ≤ ((V : ℚ) : ℝ)) :
    Summable sgTerm ∧ S21 - sgSumR X0 ≤ ((Pv + V - (count14 : ℚ) / T : ℚ) : ℝ) := by
  obtain ⟨D, segs, hvalid, hV⟩ := hreg
  have hX0 : 1 ≤ X0 := by unfold X0; norm_num
  obtain ⟨hsum, hle⟩ := S21_sub_le_of_tail hX0 hXT cRV_nonneg hvalid hpieces
  refine ⟨hsum, ?_⟩
  rw [hcount] at hle
  push_cast
  linarith

end SophieGermainBrun
