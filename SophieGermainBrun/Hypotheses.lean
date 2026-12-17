module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.FixedPoint
public import SophieGermainBrun.TailCert
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The atomic external hypotheses of the end-to-end enclosures

Three `structure`s (no `axiom`), each holding one external input and nothing derived from it:

* `CertifiedSieveSums14Hyp`: the two `2^96`-scaled sums that the companion bulk sieve
  reports at `10^14` (`SF14`, `SC14`). The count `π_{2,1}(10^14) = 132822315652` and the
  largest Sophie Germain prime `99999999999821 ≤ 10^14` are derived from them in Lean
  (`paper_partial_sum`).
* `KlyveSieveSegmentsHyp`: Riesel and Vaughan's inequality (3.20) (Ark. Mat. 21 (1983), Lemma 5,
  p. 54), as restated by Wagstaff (2021, Theorem 2), for the pair `(p, 2p + 1)` and every row
  `(L, B(L))` of the 22-row Riesel–Vaughan table: for every interval `(M, M + y]` of length `y ≥ e^L`,
  `#{p ∈ (M, M + y] : p, 2p + 1 prime} ≤ 16 c₂ y / (log y (B(L) + log y)) + 2 √y`.
  Here `16 c₂` is taken at `16 · 0.66016181584686957393` (the twin prime constant
  `c₂ = 0.6601618158468695739278…`, rounded up at the 20th decimal), and `M = 0` gives the
  bound on `π_{2,1}(y)` itself.
* `PlattTrudgianHypH`: the same inequality with Riesel and Vaughan's `B` replaced by Platt
  and Trudgian's (2020; arXiv:1803.01925, Lemma 2) `F(y) = max {0, A₆ + A₇ / log y - A₈ / (y^(1/5) log y) -
  A₉ / (y^(1/2) log y)}`, with constants rounded outward in the direction that lowers `F`
  (`A₆ = 8.72606`, `A₇ = -8.13199`, `A₈ = 22267.55 ≥ 22267.5413` from Platt–Trudgian
  Lemmas 1 & 4 rather than §4.2's inward-rounded `22267.54`, and `A₉ = 27.6336`), for every
  interval of length `y ≥ e^24`. This is the conditional input of the stacked bound.

Every theorem that uses one of them takes it as an explicit argument.
-/

@[expose] public section

namespace SophieGermainBrun

/-- The companion bulk sieve's two scaled sums at `10^14`. -/
structure CertifiedSieveSums14Hyp : Prop where
  /-- `∑_{p ≤ 10^14 SG} ⌊2^96 / p⌋ = SF14`. -/
  sumFloor_eq : sumFloor (sgFinset (10 ^ 14)) = SF14
  /-- `∑_{p ≤ 10^14 SG} ⌈2^96 / p⌉ = SC14`. -/
  sumCeil_eq : sumCeil (sgFinset (10 ^ 14)) = SC14

/-- Riesel–Vaughan (1983, Lemma 5, eq. (3.20), p. 54) / Wagstaff (2021, Theorem 2) for
`(a, b) = (2, 1)`, every table row: the
number of Sophie Germain primes in `(M, M + y]` is at most
`16 c₂ y / (log y (B(L) + log y)) + 2 √y` whenever `log y ≥ L`. -/
structure KlyveSieveSegmentsHyp : Prop where
  /-- The interval inequality for the row `(L, B)`. -/
  interval_bound : ∀ L : ℕ, ∀ B : ℚ, (L, B) ∈ TailCert.rvRowsQ → ∀ M y : ℕ,
    (L : ℝ) ≤ Real.log y →
      (sgCount (M + y) : ℝ) - (sgCount M : ℝ) ≤
        (TailCert.cRV : ℝ) * y / (Real.log y * ((B : ℝ) + Real.log y)) + 2 * Real.sqrt y

/-- Platt–Trudgian's `F(x) = max {0, A₆ + A₇ / log x - A₈ / (x^(1/5) log x) -
A₉ / (x^(1/2) log x)}` at the rounded constants. -/
noncomputable def ptF (x : ℝ) : ℝ :=
  max 0 ((TailCert.ptA6 : ℝ) + (TailCert.ptA7 : ℝ) / Real.log x -
    (TailCert.ptA8 : ℝ) / (x ^ ((1 : ℝ) / 5) * Real.log x) -
    (TailCert.ptA9 : ℝ) / (Real.sqrt x * Real.log x))

/-- Platt–Trudgian (2020; arXiv:1803.01925, Lemma 2) in Riesel–Vaughan's interval form (3.20) for `(2, 1)`:
the number of Sophie Germain primes in `(M, M + y]` is at most
`16 c₂ y / (log y (F(y) + log y)) + 2 √y` whenever `log y ≥ 24`. -/
structure PlattTrudgianHypH : Prop where
  /-- The interval inequality with Platt–Trudgian's `F`. -/
  interval_bound : ∀ M y : ℕ, (24 : ℝ) ≤ Real.log y →
    (sgCount (M + y) : ℝ) - (sgCount M : ℝ) ≤
      (TailCert.cRV : ℝ) * y / (Real.log y * (ptF y + Real.log y)) + 2 * Real.sqrt y

end SophieGermainBrun
