module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import Mathlib.Data.Rat.Floor

/-!
# Kernel-checked rational certificate for the Shift-1 Abel pieces

Pure rational (`ℚ`) computation, evaluated by the Lean kernel through `decide +kernel`
(no `native_decide`). Each `PieceCert` describes one piece `[10^14 + ya, 10^14 + yb)` of
the Abel sum `∑ (π(k) - π(10^14)) (1/k - 1/(k+1))` together with the data from which an
affine majorant `A' (k - 10^14) + K'` of the count is derived:

* a lower bound `lamA ≤ log ya` from a 3-smooth decomposition `ya = 2^aa 3^ba (1 + u)`;
* a tangent point `m` with `lamM ≤ log m` (3-smooth decomposition again) for the concave
  sieve density `y / (log y (B + log y))`, and an integer `r` for `2 √y ≤ y / r + r`;
* the sieve constant `B`: the Riesel–Vaughan row `B(L)` with `L ≤ lamA` (mode 1), or
  (mode 2, hypothesis H only) a lower value `bn / 10^12` of the Platt–Trudgian `F`
  certified from `lamA`, `p5^5 ≤ ya 2^100` and `p2^2 ≤ ya`; mode 0 is the trivial bound
  `π(k) - π(10^14) ≤ k - 10^14`.

`pieceOK` checks the side conditions, and `pieceVal` is an upper value (rounded up to
`10^-25`) of `(K' - A' X) (1/a - 1/b) + A' log (b/a)`. The real-number meaning of every
quantity is proved in `TailCertSound.lean`.
-/

@[expose] public section

namespace SophieGermainBrun.TailCert

/-- The checkpoint `x₀ = 10^14`. -/
def X0 : ℕ := 10 ^ 14

/-- Upper value of the twin prime constant `c₂` (OEIS A005597, rounded up at the 20th
decimal: `0.66016181584686957392781…`). -/
def c2Up : ℚ := 66016181584686957393 / 10 ^ 20

/-- `16 c₂` at the upper value (`8 C` with Riesel–Vaughan's `C = 2 c₂`). -/
def cRV : ℚ := 16 * c2Up

/-- Lower bound for `log 2` (Mathlib `Real.log_two_gt_d9`). -/
def L2lo : ℚ := 6931471803 / 10 ^ 10

/-- Lower bound for `log 3 = 2 log 2 + log (3/4)` (`L3lo_le_log_three`). -/
def L3lo : ℚ := 109861228814793 / 10 ^ 14

/-- Platt–Trudgian constants, each rounded outward in the direction that lowers `F` (`A₇ < 0`). -/
def ptA6 : ℚ := 872606 / 100000
/-- `A₇`. -/
def ptA7 : ℚ := -813199 / 100000
/-- `A₈` (rounded outward to `22267.55 ≥ 22267.5413` from Platt–Trudgian Lemmas 1 & 4, rather
than §4.2's inward-rounded `22267.54`). -/
def ptA8 : ℚ := 2226755 / 100
/-- `A₉` (rounded outward from Platt–Trudgian's printed bound `27.63359`). -/
def ptA9 : ℚ := 276336 / 10000

/-- Riesel–Vaughan's table (Ark. Mat. 21 (1983), p. 54): rows `(L, B(L))`. -/
def rvRowsQ : List (ℕ × ℚ) :=
  [(24, 97 / 100), (25, 231 / 100), (26, 340 / 100), (27, 428 / 100), (28, 500 / 100),
   (29, 558 / 100), (31, 645 / 100), (34, 724 / 100), (36, 756 / 100), (42, 804 / 100),
   (44, 811 / 100), (48, 82054 / 10000), (60, 8302 / 1000), (82, 83503 / 10000),
   (100, 83708 / 10000), (127, 83905 / 10000), (147, 84004 / 10000), (174, 84102 / 10000),
   (214, 84201 / 10000), (278, 84301 / 10000), (396, 844004 / 100000),
   (690, 845001 / 100000)]

/-- Partial sum `∑_{i<n} (-1)^i u^(i+1) / (i+1)` of the series of `log (1 + u)`. -/
def logSer (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSer u n + (if n % 2 = 0 then u ^ (n + 1) else -u ^ (n + 1)) / ((n : ℚ) + 1)

/-- Lower value of `log (1 + u)` for `0 ≤ u < 1` (8 terms). -/
def logLo (u : ℚ) : ℚ := logSer u 8 - u ^ 9 / (1 - u)

/-- Upper value of `log (1 + u)` for `0 ≤ u < 1` (20 terms). -/
def logUp (u : ℚ) : ℚ := logSer u 20 + u ^ 21 / (1 - u)

/-- Round down to a multiple of `1 / d`. -/
def flr (q : ℚ) (d : ℕ) : ℚ := (⌊q * d⌋ : ℚ) / d

/-- Round up to a multiple of `1 / d`. -/
def cil (q : ℚ) (d : ℕ) : ℚ := (⌈q * d⌉ : ℚ) / d

/-- `v = 2^α 3^β (1 + u)` with `un / 2^30 ≤ u < 1/8`. -/
def smoothOK (v α β un : ℕ) : Bool :=
  decide (2 ^ α * 3 ^ β ≤ v) && decide (un * (2 ^ α * 3 ^ β) ≤ (v - 2 ^ α * 3 ^ β) * 2 ^ 30) &&
    decide (un < 2 ^ 27)

/-- The lower value `α log 2 + β log 3 + log (1 + un / 2^30)` of `log v`. -/
def smoothLog (α β un : ℕ) : ℚ := α * L2lo + β * L3lo + logLo ((un : ℚ) / 2 ^ 30)

/-- Slope of the tangent of `y ↦ y / (log y (B + log y))` at `log y = σ`. -/
def Ahat (σ B : ℚ) : ℚ := 1 / (σ * (σ + B)) - (2 * σ + B) / (σ * (σ + B)) ^ 2

/-- Intercept factor of the same tangent (times the tangent point `m`). -/
def Khat (σ B : ℚ) : ℚ := (2 * σ + B) / (σ * (σ + B)) ^ 2

/-- Lower value of Platt–Trudgian's `F(x)` for `log x ≥ s`, `log x ≥ ℓ`, `x ≥ (p5 / 2^20)^5` and
`x ≥ p2^2`: `A₆ + A₇ / s - A₈ / ((p5 / 2^20) ℓ) - A₉ / (p2 ℓ)`. -/
def FloQ (s ℓ : ℚ) (p5 p2 : ℕ) : ℚ :=
  ptA6 + ptA7 / s - ptA8 / (((p5 : ℚ) / 2 ^ 20) * ℓ) - ptA9 / ((p2 : ℚ) * ℓ)

/-- Certificate of one Abel piece. -/
structure PieceCert where
  /-- Left end `ya` (in `y = t - 10^14`). -/
  ya : ℕ
  /-- `0` trivial, `1` Riesel–Vaughan row, `2` hypothesis H. -/
  mode : ℕ
  /-- Row index into `rvRowsQ` (mode 1). -/
  row : ℕ
  /-- 3-smooth decomposition of `ya`. -/
  aa : ℕ
  /-- 3-smooth decomposition of `ya`. -/
  ba : ℕ
  /-- 3-smooth decomposition of `ya` (numerator of `u` over `2^30`). -/
  ua : ℕ
  /-- `lamA = lama / 10^15 ≤ log ya`. -/
  lama : ℕ
  /-- Tangent point. -/
  m : ℕ
  /-- 3-smooth decomposition of `m`. -/
  am : ℕ
  /-- 3-smooth decomposition of `m`. -/
  bm : ℕ
  /-- 3-smooth decomposition of `m`. -/
  um : ℕ
  /-- `lamM = lamm / 10^15 ≤ log m`. -/
  lamm : ℕ
  /-- Square-root tangent parameter. -/
  r : ℕ
  /-- `(p5 / 2^20)^5 ≤ ya` (mode 2). -/
  p5 : ℕ
  /-- `p2^2 ≤ ya` (mode 2). -/
  p2 : ℕ
  /-- `B = bn / 10^12 ≤ F` (mode 2). -/
  bn : ℕ

/-- `lamA` as a rational. -/
def lamA (c : PieceCert) : ℚ := (c.lama : ℚ) / 10 ^ 15
/-- `lamM` as a rational. -/
def lamM (c : PieceCert) : ℚ := (c.lamm : ℚ) / 10 ^ 15
/-- Row key `L`. -/
def rowL (c : PieceCert) : ℚ := ((rvRowsQ.getD c.row (0, 0)).1 : ℚ)
/-- Row constant `B(L)`. -/
def rowB (c : PieceCert) : ℚ := (rvRowsQ.getD c.row (0, 0)).2
/-- The sieve constant used on the piece. -/
def Bval (c : PieceCert) : ℚ := if c.mode = 2 then (c.bn : ℚ) / 10 ^ 12 else rowB c
/-- Slope `A'` of the affine majorant. -/
def Ap (c : PieceCert) : ℚ :=
  if c.mode = 0 then 1 else cRV * Ahat (lamM c) (Bval c) + 1 / (c.r : ℚ)
/-- Intercept `K'` of the affine majorant. -/
def Kp (c : PieceCert) : ℚ :=
  if c.mode = 0 then 0 else cRV * (c.m : ℚ) * Khat (lamM c) (Bval c) + c.r
/-- Upper value of `b / a - 1`. -/
def vUp (c : PieceCert) (yb : ℕ) : ℚ := cil (((yb : ℚ) - c.ya) / ((X0 : ℚ) + c.ya)) (2 ^ 40)
/-- Upper value of the piece's contribution. -/
def pieceVal (c : PieceCert) (yb : ℕ) : ℚ :=
  cil ((Kp c - Ap c * X0) * (1 / ((X0 : ℚ) + c.ya) - 1 / ((X0 : ℚ) + yb)) +
    Ap c * logUp (vUp c yb)) (10 ^ 25)

/-- Side conditions of the RV row (mode 1). -/
def rowOK (c : PieceCert) : Bool :=
  decide (c.row < rvRowsQ.length) && decide (rowL c ≤ lamA c)

/-- Side conditions of hypothesis H (mode 2). -/
def hOK (c : PieceCert) : Bool :=
  decide (24 ≤ lamA c) && decide (0 < c.p5) && decide (c.p5 ^ 5 ≤ c.ya * 2 ^ 100) &&
    decide (0 < c.p2) && decide (c.p2 ^ 2 ≤ c.ya) &&
    decide ((c.bn : ℚ) / 10 ^ 12 ≤ FloQ (lamA c) (lamA c) c.p5 c.p2) && decide (c.bn ≤ 9 * 10 ^ 12)

/-- Side conditions of a tangent piece (modes 1 and 2). -/
def tangentOK (c : PieceCert) : Bool :=
  smoothOK c.ya c.aa c.ba c.ua && decide (lamA c ≤ smoothLog c.aa c.ba c.ua) &&
    smoothOK c.m c.am c.bm c.um && decide (lamM c ≤ smoothLog c.am c.bm c.um) &&
    decide (24 ≤ lamM c) && decide (1 ≤ c.r) && decide (0 ≤ Ap c) &&
    decide (24 ≤ lamA c) && decide (0 ≤ Bval c) &&
    ((c.mode == 1 && rowOK c) || (c.mode == 2 && hOK c))

/-- All side conditions of a piece ending at `yb`. -/
def pieceOK (allowH : Bool) (c : PieceCert) (yb : ℕ) : Bool :=
  decide (c.ya < yb) && decide (vUp c yb < 1 / 4) &&
    ((c.mode == 0 && c.ya == 0) || (tangentOK c && (allowH || c.mode != 2)))

/-- Right end of the current piece: the next piece's left end, or `yEnd`. -/
def nextYa : List PieceCert → ℕ → ℕ
  | [], yEnd => yEnd
  | c :: _, _ => c.ya

/-- Check every piece. -/
def checkPieces (allowH : Bool) : List PieceCert → ℕ → Bool
  | [], _ => true
  | c :: rest, yEnd => pieceOK allowH c (nextYa rest yEnd) && checkPieces allowH rest yEnd

/-- Sum of the piece values. -/
def sumPieces : List PieceCert → ℕ → ℚ
  | [], _ => 0
  | c :: rest, yEnd => pieceVal c (nextYa rest yEnd) + sumPieces rest yEnd

/-- The whole certificate check. -/
def certOK (allowH : Bool) (ps : List PieceCert) (yEnd : ℕ) (total : ℚ) : Bool :=
  checkPieces allowH ps yEnd && decide (sumPieces ps yEnd ≤ total)

/-! ### Region III: the closed-form tail past the last piece -/

/-- `10^-10`, the width allowed between `s` and `log ⌈e^s⌉` for `s ≥ 24`. -/
def eps10 : ℚ := 1 / 10 ^ 10

/-- Lower value of `e` (Mathlib `Real.exp_one_gt_d9`). -/
def eLo : ℚ := 27182818283 / 10 ^ 10

/-- Lower value of `exp s` for `s ≥ 0`: `e^⌊s⌋ (1 + (s - ⌊s⌋))`. -/
def expLo (s : ℚ) : ℚ := eLo ^ ⌊s⌋₊ * (1 + (s - ⌊s⌋₊))

/-- `u` with `1 + u` an upper value of `log b (log a + D) / (log a (log b + D))` when
`lo ≤ log a` and `log b ≤ s + 10^-10`. -/
def segU (lo D s : ℚ) : ℚ := (s + eps10) * (lo + D) / (lo * (s + eps10 + D)) - 1

/-- `u` with `1 + u` an upper value of `(log a + D) / log a` when `lo ≤ log a`. -/
def tailU (lo D : ℚ) : ℚ := (lo + D) / lo - 1

/-- Upper value of the closed-form tail `∑ (C / D_j) log (…)`: the segment starting at
`log a ≥ lo` with constant `D`, then one segment per entry `(s, D')` starting at `⌈e^s⌉`. -/
def rvTailQ (C : ℚ) : ℚ → ℚ → List (ℚ × ℚ) → ℚ
  | lo, D, [] => C / D * logUp (tailU lo D)
  | lo, D, (s, D') :: rest => C / D * logUp (segU lo D s) + rvTailQ C s D' rest

/-- Side conditions of `rvTailQ`. -/
def rvTailOK : ℚ → ℚ → List (ℚ × ℚ) → Bool
  | lo, D, [] =>
      decide (24 ≤ lo) && decide (0 < D) && decide (0 ≤ tailU lo D) && decide (tailU lo D < 1 / 4)
  | lo, D, (s, D') :: rest =>
      decide (24 ≤ lo) && decide (0 < D) && decide (lo ≤ s) && decide (0 ≤ segU lo D s) &&
        decide (segU lo D s < 1 / 4) && rvTailOK s D' rest

/-- The first cut point `⌈e^s⌉` lies at or above `T`. -/
def firstOK (T : ℕ) : List (ℚ × ℚ) → Bool
  | [] => true
  | (s, _) :: _ => decide (0 ≤ s) && decide ((T : ℚ) ≤ expLo s)

/-- The Riesel–Vaughan rows after row `i0`, as segments `(L, B(L))`. -/
def rvSegs (i0 : ℕ) : List (ℚ × ℚ) :=
  (rvRowsQ.drop (i0 + 1)).map (fun r => ((r.1 : ℚ), r.2))

/-- Region III data with Riesel–Vaughan rows from `T` on: `T = 2^aT 3^bT (1 + u)` with
`uT / 2^30 ≤ u`, `lamT = lama / 10^15 ≤ log T`, start row `i0`, and `rT^2 ≤ T`. -/
structure RVRegion where
  /-- Start of region III. -/
  T : ℕ
  /-- 3-smooth decomposition of `T`. -/
  aT : ℕ
  /-- 3-smooth decomposition of `T`. -/
  bT : ℕ
  /-- 3-smooth decomposition of `T`. -/
  uT : ℕ
  /-- `lamT = lama / 10^15`. -/
  lama : ℕ
  /-- Start row. -/
  i0 : ℕ
  /-- `rT^2 ≤ T`. -/
  rT : ℕ

/-- Side conditions of an `RVRegion`. -/
def rvRegionOK (g : RVRegion) : Bool :=
  smoothOK g.T g.aT g.bT g.uT && decide ((g.lama : ℚ) / 10 ^ 15 ≤ smoothLog g.aT g.bT g.uT) &&
    decide (g.i0 < rvRowsQ.length) &&
    decide (((rvRowsQ.getD g.i0 (0, 0)).1 : ℚ) ≤ (g.lama : ℚ) / 10 ^ 15) &&
    rvTailOK ((g.lama : ℚ) / 10 ^ 15) (rvRowsQ.getD g.i0 (0, 0)).2 (rvSegs g.i0) &&
    firstOK g.T (rvSegs g.i0) && decide (0 < g.rT) && decide (g.rT ^ 2 ≤ g.T)

/-- Upper value of region III with Riesel–Vaughan rows (closed forms plus `4 / √T`). -/
def rvRegionVal (g : RVRegion) : ℚ :=
  rvTailQ cRV ((g.lama : ℚ) / 10 ^ 15) (rvRowsQ.getD g.i0 (0, 0)).2 (rvSegs g.i0) + 4 / g.rT

/-- Segments under hypothesis H: from `⌈e^s⌉` on, the constant `FloQ s lamT p5 p2`. -/
def hSegs (lamT : ℚ) (p5 p2 : ℕ) (ss : List ℚ) : List (ℚ × ℚ) :=
  ss.map (fun s => (s, FloQ s lamT p5 p2))

/-- Region III data under hypothesis H from `T` on, with `(p5 / 2^20)^5 ≤ T`, `p2^2 ≤ T`, and
the segment starts `ss`. -/
structure HRegion where
  /-- Start of region III. -/
  T : ℕ
  /-- 3-smooth decomposition of `T`. -/
  aT : ℕ
  /-- 3-smooth decomposition of `T`. -/
  bT : ℕ
  /-- 3-smooth decomposition of `T`. -/
  uT : ℕ
  /-- `lamT = lama / 10^15`. -/
  lama : ℕ
  /-- `(p5 / 2^20)^5 ≤ T`. -/
  p5 : ℕ
  /-- `p2^2 ≤ T`. -/
  p2 : ℕ
  /-- `rT^2 ≤ T`. -/
  rT : ℕ
  /-- Segment starts (in `log t`). -/
  ss : List ℚ

/-- `lamT` of an `HRegion`. -/
def HRegion.lam (g : HRegion) : ℚ := (g.lama : ℚ) / 10 ^ 15

/-- Side conditions of an `HRegion`. -/
def hRegionOK (g : HRegion) : Bool :=
  smoothOK g.T g.aT g.bT g.uT && decide (g.lam ≤ smoothLog g.aT g.bT g.uT) &&
    decide (0 < g.p5) && decide (g.p5 ^ 5 ≤ g.T * 2 ^ 100) && decide (0 < g.p2) &&
    decide (g.p2 ^ 2 ≤ g.T) &&
    rvTailOK g.lam (FloQ g.lam g.lam g.p5 g.p2) (hSegs g.lam g.p5 g.p2 g.ss) &&
    firstOK g.T (hSegs g.lam g.p5 g.p2 g.ss) && decide (0 < g.rT) && decide (g.rT ^ 2 ≤ g.T)

/-- Upper value of region III under hypothesis H. -/
def hRegionVal (g : HRegion) : ℚ :=
  rvTailQ cRV g.lam (FloQ g.lam g.lam g.p5 g.p2) (hSegs g.lam g.p5 g.p2 g.ss) + 4 / g.rT

/-- `π_{2,1}(10^14)` (`paper_partial_sum`). -/
def count14 : ℕ := 132822315652

end SophieGermainBrun.TailCert
