module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.TailBounds
public import SophieGermainBrun.TailCertSound
public import SophieGermainBrun.TailDecide

import Mathlib.Tactic

/-!
# The three enclosures end to end, from atomic external hypotheses

Every theorem here takes only the atomic hypotheses of `Hypotheses.lean` as arguments:

* `CertifiedSieveSums14Hyp` (the two scaled sums of the bulk sieve at `10^14`),
* `KlyveSieveSegmentsHyp` (Riesel–Vaughan (1983, Lemma 5, eq. (3.20), p. 54) / Wagstaff (2021, Theorem 2) for `(2, 1)`),
* `PlattTrudgianHypH` (Platt–Trudgian's `F` in the same inequality; stacked bound only).

Summability of `∑ 1/p` over Sophie Germain primes `p` (`sgTerm`) and the three tail bounds
are proved here, from the kernel-checked certificates of `TailDecide.lean` and their
soundness (`TailCertSound.lean`):

| bound | tail `S - S(10^14) ≤` | enclosure | hypotheses |
|---|---|---|---|
| landed | `0.2919024432` | `1.4929175 < S < 1.7848201` | sums, Klyve |
| Shift-1 | `0.2855498448` | `1.4929175 < S < 1.7784675` | sums, Klyve |
| stacked | `0.2838126177` | `1.4929175 < S < 1.7767303` | sums, Klyve, Platt–Trudgian |
-/

@[expose] public section

namespace SophieGermainBrun

open Finset TailCert

/-- The count `π_{2,1}(10^14) = 132822315652` from the two scaled sums: their difference is
`π_{2,1}(10^14) - 1` (`sumCeil_sub_sumFloor_sg`). -/
theorem sgCount_X0_of_sums (hC : CertifiedSieveSums14Hyp) : sgCount X0 = count14 := by
  have hdiff := sumCeil_sub_sumFloor_sg (N := 10 ^ 14) (by norm_num)
  rw [hC.sumFloor_eq, hC.sumCeil_eq] at hdiff
  have hpos : 1 ≤ sgCount (10 ^ 14) := by
    unfold sgCount
    exact Finset.card_pos.mpr ⟨2, two_mem_sgFinset (by norm_num)⟩
  unfold SF14 SC14 at hdiff
  have h : sgCount (10 ^ 14) = 132822315652 := by omega
  exact h

/-- The partial sum at `10^14` from the two scaled sums: `π_{2,1}(10^14) = 132822315652`, the
largest Sophie Germain prime up to `10^14` is `99999999999821`, and
`1.4929175838939786984992 ≤ S(10^14) ≤ 1.4929175838939787001757` (the statement of
`paper_partial_sum`, from `CertifiedSieveSums14Hyp`). -/
theorem partial_sum_of_sums (hC : CertifiedSieveSums14Hyp) :
    sgCount (10 ^ 14) = 132822315652 ∧
      (Nat.Prime 99999999999821 ∧ Nat.Prime (2 * 99999999999821 + 1)) ∧
      (∀ n : ℕ, 99999999999821 < n → n ≤ 10 ^ 14 → ¬ IsSophieGermain n) ∧
      (14929175838939786984992 : ℝ) / 10 ^ 22 ≤ sgSumR (10 ^ 14) ∧
      sgSumR (10 ^ 14) ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 := by
  have hfp := sg_fixedPoint_enclosure (10 ^ 14)
  rw [hC.sumFloor_eq, hC.sumCeil_eq] at hfp
  have hdec := record14_decimal_enclosure
  exact ⟨sgCount_X0_of_sums hC, ⟨prime_99999999999821, prime_199999999999643⟩,
    largest_sg_le_10_pow_14, le_trans hdec.1 hfp.1, le_trans hfp.2 hdec.2⟩

/-- The certificate check splits into the piece checks and the value bound. -/
theorem certOK_spec {allowH : Bool} {ps : List PieceCert} {yEnd : ℕ} {total : ℚ}
    (h : certOK allowH ps yEnd total = true) :
    checkPieces allowH ps yEnd = true ∧ sumPieces ps yEnd ≤ total := by
  simpa only [certOK, Bool.and_eq_true, decide_eq_true_eq] using h

/-- The weighted sum over the pieces of a passing certificate that starts at `10^14`. -/
theorem pieces_bound {allowH : Bool} (hK : KlyveSieveSegmentsHyp)
    (hH : allowH = true → PlattTrudgianHypH) {ps : List PieceCert} {yEnd : ℕ} {total : ℚ}
    (hok : certOK allowH ps yEnd total = true) (hfirst : nextYa ps yEnd = 0) :
    ∑ k ∈ Ico X0 (X0 + yEnd),
        ((sgCount k : ℝ) - (sgCount X0 : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      ((total : ℚ) : ℝ) := by
  obtain ⟨hcheck, htotal⟩ := certOK_spec hok
  obtain ⟨-, hsum⟩ := checkPieces_sound hK hH ps yEnd hcheck
  rw [hfirst, Nat.add_zero] at hsum
  exact hsum.trans (by exact_mod_cast htotal)

/-- From a rational bound `q ≤ t` on the certified value to the real tail bound. -/
theorem tail_of_value {T : ℕ} {Pv V t : ℚ} (hXT : X0 ≤ T) (hcount : sgCount X0 = count14)
    (hpieces : ∑ k ∈ Ico X0 T,
      ((sgCount k : ℝ) - (sgCount X0 : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
        ((Pv : ℚ) : ℝ))
    (hreg : ∃ (D : ℝ) (segs : List (ℕ × ℝ)), RvTailValid (cRV : ℝ) T D segs ∧
      rvTailCF (cRV : ℝ) T D segs + 4 / Real.sqrt T ≤ ((V : ℚ) : ℝ))
    (hval : Pv + V - (count14 : ℚ) / T ≤ t) :
    Summable sgTerm ∧ S21 - sgSumR (10 ^ 14) ≤ ((t : ℚ) : ℝ) := by
  obtain ⟨hsum, hle⟩ := S21_sub_le_of_cert hXT hcount hpieces hreg
  exact ⟨hsum, hle.trans (by exact_mod_cast hval)⟩

/-- **Summability.** The series `∑_{p, 2p+1 prime} 1/p` (`sgTerm`) converges, from the
Riesel–Vaughan/Klyve sieve inequality alone. -/
theorem sgTerm_summable (hK : KlyveSieveSegmentsHyp) : Summable sgTerm := by
  obtain ⟨D, segs, hvalid, -⟩ := rvRegion_sound hK regLanded_ok
  rw [regLanded_T] at hvalid
  have hX0 : 1 ≤ X0 := by unfold X0; norm_num
  exact (S21_sub_le_of_tail (Pv := 0) hX0 le_rfl cRV_nonneg hvalid (by simp)).1

/-- **Landed tail.** `S - S(10^14) ≤ 0.2919024432`, from the scaled sums and the
Riesel–Vaughan/Klyve rows applied from `10^14` on. -/
theorem tail_landed (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    Summable sgTerm ∧ S21 - sgSumR (10 ^ 14) ≤ (2919024432 : ℝ) / 10 ^ 10 := by
  have hreg := rvRegion_sound hK regLanded_ok
  have hval := landed_value
  rw [regLanded_T] at hreg hval
  obtain ⟨hsum, hle⟩ := tail_of_value (Pv := 0) le_rfl (sgCount_X0_of_sums hC) (by simp)
    hreg hval
  exact ⟨hsum, hle.trans_eq (by norm_num)⟩

/-- **Shift-1 tail.** `S - S(10^14) ≤ 0.2855498448`, from the scaled sums and the
Riesel–Vaughan/Klyve rows applied on shifted intervals: 101 certified pieces on
`[10^14, T)`, then the closed-form tail from `T`. -/
theorem tail_shift1 (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    Summable sgTerm ∧ S21 - sgSumR (10 ^ 14) ≤ (2855498448 : ℝ) / 10 ^ 10 := by
  have hpieces := pieces_bound hK (fun h => absurd h Bool.false_ne_true) shift_pieces_ok
    shift_first
  have hreg := rvRegion_sound hK regShift_ok
  have hval := shift_value
  rw [regShift_T] at hreg hval
  obtain ⟨hsum, hle⟩ := tail_of_value (Nat.le_add_right _ _) (sgCount_X0_of_sums hC) hpieces
    hreg hval
  exact ⟨hsum, hle.trans_eq (by norm_num)⟩

/-- **Stacked tail (conditional on Platt–Trudgian).** `S - S(10^14) ≤ 0.2838126177`: 1227
certified pieces on `[10^14, T)` using the better of the Riesel–Vaughan rows and
Platt–Trudgian's `F`, then the closed-form tail from `T` under Platt–Trudgian. -/
theorem tail_stacked (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp)
    (hH : PlattTrudgianHypH) :
    Summable sgTerm ∧ S21 - sgSumR (10 ^ 14) ≤ (2838126177 : ℝ) / 10 ^ 10 := by
  have hpieces := pieces_bound hK (fun _ => hH) stack_pieces_ok stack_first
  have hreg := hRegion_sound hH regStack_ok
  have hval := stack_value
  rw [regStack_T] at hreg hval
  obtain ⟨hsum, hle⟩ := tail_of_value (Nat.le_add_right _ _) (sgCount_X0_of_sums hC) hpieces
    hreg hval
  exact ⟨hsum, hle.trans_eq (by norm_num)⟩

/-- **Landed enclosure, end to end.** From the scaled sums at `10^14` and the
Riesel–Vaughan/Klyve sieve inequality: `1.4929175 < S < 1.7848201`. -/
theorem sophie_germain_enclosure_landed_e2e (hC : CertifiedSieveSums14Hyp)
    (hK : KlyveSieveSegmentsHyp) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17848201 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17849 : ℝ) / 10000) := by
  obtain ⟨hsum, htail⟩ := tail_landed hC hK
  exact sophie_germain_enclosure_landed hsum hC.sumFloor_eq hC.sumCeil_eq
    (htail.trans (by norm_num))

/-- **Shift-1 enclosure, end to end.** From the scaled sums at `10^14` and the
Riesel–Vaughan/Klyve sieve inequality: `1.4929175 < S < 1.7784675`. -/
theorem sophie_germain_enclosure_shift1_e2e (hC : CertifiedSieveSums14Hyp)
    (hK : KlyveSieveSegmentsHyp) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17784675 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17785 : ℝ) / 10000) := by
  obtain ⟨hsum, htail⟩ := tail_shift1 hC hK
  exact sophie_germain_enclosure_shift1 hsum hC.sumFloor_eq hC.sumCeil_eq
    (htail.trans (by norm_num))

/-- **Stacked enclosure, end to end (conditional on Platt–Trudgian).** From the scaled sums
at `10^14`, the Riesel–Vaughan/Klyve sieve inequality and Platt–Trudgian's `F` in the same
inequality: `1.4929175 < S < 1.7767303`. -/
theorem sophie_germain_enclosure_stacked_e2e (hC : CertifiedSieveSums14Hyp)
    (hK : KlyveSieveSegmentsHyp) (hH : PlattTrudgianHypH) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17767303 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17768 : ℝ) / 10000) := by
  obtain ⟨hsum, htail⟩ := tail_stacked hC hK hH
  exact sophie_germain_enclosure_pt hsum hC.sumFloor_eq hC.sumCeil_eq
    (htail.trans (by norm_num))

end SophieGermainBrun
