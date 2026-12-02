module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Palomar Challenge: the sum of reciprocals of Sophie Germain primes

Self-contained definitions of Sophie Germain primes (`p` and `2p + 1` both prime), their count
`π_{2,1}(N)`, the partial sums `S(N) = ∑_{p ≤ N} 1/p`, the series `S = ∑_p 1/p` (`S21`), the
`2^96`-scaled floor and ceiling sums of the bulk sieve, and the three atomic external
hypotheses:

* `CertifiedSieveSums14Hyp`: the two scaled sums the bulk sieve reports at `10^14`;
* `KlyveSieveSegmentsHyp`: Riesel and Vaughan's sieve inequality (3.20) (Ark. Mat. 21 (1983),
  Lemma 5, table p. 54; restated by Wagstaff 2021, Theorem 2) for the pair `(p, 2p + 1)` on every
  interval `(M, M + y]` with `log y ≥ L`, for every row `(L, B(L))` of their table;
* `PlattTrudgianHypH`: the same inequality with Platt and Trudgian's (2018, Lemma 2) `F(y)` in
  place of `B(L)`, for `log y ≥ 24` (used only by the stacked bound).

Nine compared statements, each with a `sorry` placeholder here; `Solution.lean` re-exports their
proofs (module `SophieGermainBrun.Compared` of the library):

* `fixed_point_enclosure` (no hypothesis): the scaled sums enclose `S(N)` and differ by
  `π_{2,1}(N) - 1`;
* `partial_sum_10_14` (sums only): `π_{2,1}(10^14) = 132822315652`, the largest Sophie Germain
  prime up to `10^14` is `99999999999821`, and a 22-place enclosure of `S(10^14)`;
* `summable_sgTerm` (Klyve only): the series converges;
* `tail_landed`, `tail_shift1` (sums and Klyve), `tail_stacked` (sums, Klyve and
  Platt–Trudgian): `S - S(10^14) ≤ 0.2919024432`, `≤ 0.2855498448`, `≤ 0.2838126177`;
* `enclosure_landed`, `enclosure_shift1` (sums and Klyve), `enclosure_stacked` (sums, Klyve
  and Platt–Trudgian): `1.4929175 < S` and `S < 1.7848201`, `< 1.7784675`, `< 1.7767303`.
-/

@[expose] public section

namespace SophieGermainBrunChallenge

/-- `p` is a Sophie Germain prime: `p` and `2p + 1` are both prime. -/
def IsSophieGermain (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (2 * p + 1)

instance instDecidablePredIsSophieGermain : DecidablePred IsSophieGermain := fun p =>
  inferInstanceAs (Decidable (Nat.Prime p ∧ Nat.Prime (2 * p + 1)))

/-- The Sophie Germain primes `p ≤ N`. -/
def sgFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter IsSophieGermain

/-- `π_{2,1}(N)`, the number of Sophie Germain primes `p ≤ N`. -/
def sgCount (N : ℕ) : ℕ :=
  (sgFinset N).card

/-- The partial sum `S(N) = ∑_{p ≤ N} 1/p` over Sophie Germain primes. -/
noncomputable def sgSumR (N : ℕ) : ℝ :=
  ∑ p ∈ sgFinset N, (1 : ℝ) / p

/-- The `p`-th term of the series: `1/p` if `p` is a Sophie Germain prime, else `0`. -/
noncomputable def sgTerm (p : ℕ) : ℝ :=
  if IsSophieGermain p then (1 : ℝ) / (p : ℝ) else 0

/-- `S = ∑_p 1/p` over all Sophie Germain primes. -/
noncomputable def S21 : ℝ :=
  ∑' p : ℕ, sgTerm p

/-- The fixed-point scale `2^96` of the bulk sieve. -/
def W : ℕ := 2 ^ 96

/-- `∑_{p ∈ S} ⌊2^96 / p⌋`. -/
def sumFloor (S : Finset ℕ) : ℕ := ∑ p ∈ S, W / p

/-- `∑_{p ∈ S} ⌈2^96 / p⌉`. -/
def sumCeil (S : Finset ℕ) : ℕ := ∑ p ∈ S, (W + p - 1) / p

/-- The floor sum the bulk sieve reports at `10^14`. -/
def SF14 : ℕ := 118281116957155007512238473743

/-- The ceiling sum the bulk sieve reports at `10^14`. -/
def SC14 : ℕ := 118281116957155007645060789394

/-- `16 c₂`, with the twin prime constant `c₂ = 0.6601618158468695739278…` rounded up at the
20th decimal. -/
def cRV : ℚ := 16 * (66016181584686957393 / 10 ^ 20)

/-- Riesel and Vaughan's table (Ark. Mat. 21 (1983), p. 54): rows `(L, B(L))`. -/
def rvRowsQ : List (ℕ × ℚ) :=
  [(24, 97 / 100), (25, 231 / 100), (26, 340 / 100), (27, 428 / 100), (28, 500 / 100),
   (29, 558 / 100), (31, 645 / 100), (34, 724 / 100), (36, 756 / 100), (42, 804 / 100),
   (44, 811 / 100), (48, 82054 / 10000), (60, 8302 / 1000), (82, 83503 / 10000),
   (100, 83708 / 10000), (127, 83905 / 10000), (147, 84004 / 10000), (174, 84102 / 10000),
   (214, 84201 / 10000), (278, 84301 / 10000), (396, 844004 / 100000),
   (690, 845001 / 100000)]

/-- Platt and Trudgian's `A₆`. -/
def ptA6 : ℚ := 872606 / 100000

/-- Platt and Trudgian's `A₇`. -/
def ptA7 : ℚ := -813199 / 100000

/-- Platt and Trudgian's `A₈` (rounded outward to `22267.55 ≥ 22267.5413` from Lemmas 1 & 4,
rather than §4.2's inward-rounded `22267.54`). -/
def ptA8 : ℚ := 2226755 / 100

/-- Platt and Trudgian's `A₉`. -/
def ptA9 : ℚ := 276336 / 10000

/-- Platt and Trudgian's `F(x) = max {0, A₆ + A₇ / log x - A₈ / (x^(1/5) log x) -
A₉ / (x^(1/2) log x)}`. -/
noncomputable def ptF (x : ℝ) : ℝ :=
  max 0 ((ptA6 : ℝ) + (ptA7 : ℝ) / Real.log x -
    (ptA8 : ℝ) / (x ^ ((1 : ℝ) / 5) * Real.log x) -
    (ptA9 : ℝ) / (Real.sqrt x * Real.log x))

/-- The two scaled sums the bulk sieve reports at `10^14`. -/
def CertifiedSieveSums14Hyp : Prop :=
  sumFloor (sgFinset (10 ^ 14)) = SF14 ∧ sumCeil (sgFinset (10 ^ 14)) = SC14

/-- Riesel–Vaughan (1983, Lemma 5, eq. (3.20), table p. 54; Wagstaff 2021, Theorem 2) for `(2, 1)`,
every table row: the number of Sophie Germain primes in `(M, M + y]` is at most
`16 c₂ y / (log y (B(L) + log y)) + 2 √y` whenever `log y ≥ L`. -/
def KlyveSieveSegmentsHyp : Prop :=
  ∀ L : ℕ, ∀ B : ℚ, (L, B) ∈ rvRowsQ → ∀ M y : ℕ,
    (L : ℝ) ≤ Real.log y →
      (sgCount (M + y) : ℝ) - (sgCount M : ℝ) ≤
        (cRV : ℝ) * y / (Real.log y * ((B : ℝ) + Real.log y)) + 2 * Real.sqrt y

/-- Platt–Trudgian (2018, Lemma 2) in Riesel–Vaughan's interval form (3.20) for `(2, 1)`: the
number of Sophie Germain primes in `(M, M + y]` is at most
`16 c₂ y / (log y (F(y) + log y)) + 2 √y` whenever `log y ≥ 24`. -/
def PlattTrudgianHypH : Prop :=
  ∀ M y : ℕ, (24 : ℝ) ≤ Real.log y →
    (sgCount (M + y) : ℝ) - (sgCount M : ℝ) ≤
      (cRV : ℝ) * y / (Real.log y * (ptF y + Real.log y)) + 2 * Real.sqrt y

/-- The scaled sums enclose `S(N)` and differ by `π_{2,1}(N) - 1`. -/
theorem fixed_point_enclosure (N : ℕ) (hN : 2 ≤ N) :
    (sumFloor (sgFinset N) : ℝ) / (W : ℝ) ≤ sgSumR N ∧
      sgSumR N ≤ (sumCeil (sgFinset N) : ℝ) / (W : ℝ) ∧
      sumCeil (sgFinset N) - sumFloor (sgFinset N) = sgCount N - 1 := by
  sorry

/-- The partial sum at `10^14` from the two scaled sums. -/
theorem partial_sum_10_14 (hC : CertifiedSieveSums14Hyp) :
    sgCount (10 ^ 14) = 132822315652 ∧
      (Nat.Prime 99999999999821 ∧ Nat.Prime (2 * 99999999999821 + 1)) ∧
      (∀ n : ℕ, 99999999999821 < n → n ≤ 10 ^ 14 → ¬ IsSophieGermain n) ∧
      (14929175838939786984992 : ℝ) / 10 ^ 22 ≤ sgSumR (10 ^ 14) ∧
      sgSumR (10 ^ 14) ≤ (14929175838939787001757 : ℝ) / 10 ^ 22 := by
  sorry

/-- The series `∑_p 1/p` over Sophie Germain primes converges. -/
theorem summable_sgTerm (hK : KlyveSieveSegmentsHyp) : Summable sgTerm := by
  sorry

/-- Landed tail: `S - S(10^14) ≤ 0.2919024432`. -/
theorem tail_landed (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    S21 - sgSumR (10 ^ 14) ≤ (2919024432 : ℝ) / 10 ^ 10 := by
  sorry

/-- Shift-1 tail: `S - S(10^14) ≤ 0.2855498448`. -/
theorem tail_shift1 (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    S21 - sgSumR (10 ^ 14) ≤ (2855498448 : ℝ) / 10 ^ 10 := by
  sorry

/-- Stacked tail (conditional on Platt–Trudgian): `S - S(10^14) ≤ 0.2838126177`. -/
theorem tail_stacked (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp)
    (hH : PlattTrudgianHypH) :
    S21 - sgSumR (10 ^ 14) ≤ (2838126177 : ℝ) / 10 ^ 10 := by
  sorry

/-- Landed enclosure: `1.4929175 < S < 1.7848201`. -/
theorem enclosure_landed (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17848201 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17849 : ℝ) / 10000) := by
  sorry

/-- Shift-1 enclosure: `1.4929175 < S < 1.7784675`. -/
theorem enclosure_shift1 (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17784675 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17785 : ℝ) / 10000) := by
  sorry

/-- Stacked enclosure (conditional on Platt–Trudgian): `1.4929175 < S < 1.7767303`. -/
theorem enclosure_stacked (hC : CertifiedSieveSums14Hyp) (hK : KlyveSieveSegmentsHyp)
    (hH : PlattTrudgianHypH) :
    ((14929175 : ℝ) / 10 ^ 7 < S21 ∧ S21 < (17767303 : ℝ) / 10 ^ 7) ∧
      ((14929 : ℝ) / 10000 < S21 ∧ S21 < (17768 : ℝ) / 10000) := by
  sorry

end SophieGermainBrunChallenge
