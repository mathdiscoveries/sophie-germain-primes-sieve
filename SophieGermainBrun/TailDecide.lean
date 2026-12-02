module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun.TailCertShiftData
public import SophieGermainBrun.TailCertStackData

/-!
# Kernel evaluation of the tail certificates

Each statement below is a closed Boolean or rational fact about the generated data, proved by
`decide +kernel`: the Lean kernel itself evaluates the checker (no `native_decide`, no
compiled code is trusted). Their real-number meaning comes from `TailCertSound.lean`.

* Landed (Riesel–Vaughan rows from `10^14` on): `rvRegionOK regLanded` and the value
  `rvRegionVal regLanded - π(10^14) / 10^14 ≤ 0.2919024432`.
* Shift-1: the 101 pieces on `[10^14, T)` (`certOK false`), region III from `T` with
  Riesel–Vaughan rows, and the value `≤ 0.2855498448`.
* Stacked: the 1227 pieces (`certOK true`, hypothesis H allowed), region III from `T` under
  hypothesis H, and the value `≤ 0.2838126177`.
-/

@[expose] public section

namespace SophieGermainBrun.TailCert

/-- Landed region III passes its checks. -/
theorem regLanded_ok : rvRegionOK regLanded = true := by decide +kernel

/-- Landed region III starts at `10^14`. -/
theorem regLanded_T : regLanded.T = X0 := by decide +kernel

/-- Landed value: `0 + V - π(10^14) / 10^14 ≤ 0.2919024432`. -/
theorem landed_value :
    (0 : ℚ) + rvRegionVal regLanded - (count14 : ℚ) / regLanded.T ≤ 2919024432 / 10 ^ 10 := by
  decide +kernel

/-- The Shift-1 pieces pass their checks. -/
theorem shift_pieces_ok : certOK false piecesShift yEndShift totalShift = true := by
  decide +kernel

/-- The Shift-1 pieces start at `10^14`. -/
theorem shift_first : nextYa piecesShift yEndShift = 0 := by decide +kernel

/-- Shift-1 region III passes its checks. -/
theorem regShift_ok : rvRegionOK regShift = true := by decide +kernel

/-- Shift-1 region III starts where the pieces end. -/
theorem regShift_T : regShift.T = X0 + yEndShift := by decide +kernel

/-- Shift-1 value: `Pv + V - π(10^14) / T ≤ 0.2855498448`. -/
theorem shift_value :
    totalShift + rvRegionVal regShift - (count14 : ℚ) / regShift.T ≤ 2855498448 / 10 ^ 10 := by
  decide +kernel

/-- The stacked pieces pass their checks (hypothesis H allowed). -/
theorem stack_pieces_ok : certOK true piecesStack yEndStack totalStack = true := by
  decide +kernel

/-- The stacked pieces start at `10^14`. -/
theorem stack_first : nextYa piecesStack yEndStack = 0 := by decide +kernel

/-- Stacked region III passes its checks. -/
theorem regStack_ok : hRegionOK regStack = true := by decide +kernel

/-- Stacked region III starts where the pieces end. -/
theorem regStack_T : regStack.T = X0 + yEndStack := by decide +kernel

/-- Stacked value: `Pv + V - π(10^14) / T ≤ 0.2838126177`. -/
theorem stack_value :
    totalStack + hRegionVal regStack - (count14 : ℚ) / regStack.T ≤ 2838126177 / 10 ^ 10 := by
  decide +kernel

end SophieGermainBrun.TailCert
