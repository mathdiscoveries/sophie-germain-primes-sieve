module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic

/-!
# Sophie Germain & Safe Prime Structure, Löh Cunningham-Chain Bound, and Record Certificates

Unconditional kernel-verified number-theoretic foundations for the Sophie Germain Brun constant
`S_{2,1} = ∑_{p SG} 1/p`:

1. Core definitions `IsSophieGermain`, `IsSafePrime`, and their equivalence `isSafePrime_iff`.
2. Modular arithmetic laws (`known-results.md` Lemmas 1–3):
   - `sg_mod_three`, `sg_mod_six`, `safe_mod_twelve`, `isSafePrime_mod_twelve`,
   - general odd-prime exclusion `sg_general_mod`,
   - base-10 last-digit exclusions `sg_mod_five_eq_two`, `sg_mod_ten_ne_seven`, `sg_mod_ten`.
3. Löh (1989) / `known-results.md` Lemma 4 — no infinite Cunningham chain of the first kind:
   closed form `cunningham p k + 1 = 2 ^ k * (p + 1)`, Fermat's Little Theorem divisibility
   `p ∣ cunningham p (p - 1)`, and termination `cunningham_not_prime_at_pred`,
   `cunningham_chain_bounded`, `cunningham_chain_finite`.
4. Exact finite sets `sgFinset`, counts `sgCount`, and reciprocal sums `sgSumQ`, `sgSumR`, with a
   fast verified kernel primality checker giving `sgFinset 100`, `sgCount 100 = 10`,
   `1.26874575999 < sgSumQ 100 < 1.26874576000`, and `sgCount 1000 = 37`.
5. Pure-kernel binary `modPow` + `lucas_primality` Pratt certificate engine proving
   `IsSophieGermain 99999999999821 ∧ 99999999999821 ≤ 10 ^ 14` together with an unconditional
   29-witness gap proof `largest_sg_le_10_pow_14` that `99999999999821` is the largest Sophie
   Germain prime `≤ 10 ^ 14`.
-/

@[expose] public section

namespace SophieGermainBrun

/-! ### 1. Core Definitions and Basic Equivalence -/

/-- A natural number `p` is a Sophie Germain prime iff both `p` and `2 * p + 1` are prime. -/
def IsSophieGermain (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (2 * p + 1)

instance : DecidablePred IsSophieGermain := fun p =>
  inferInstanceAs (Decidable (Nat.Prime p ∧ Nat.Prime (2 * p + 1)))

/-- A natural number `q` is a safe prime iff `q` is prime and `q = 2 * p + 1` for some prime `p`. -/
def IsSafePrime (q : ℕ) : Prop :=
  Nat.Prime q ∧ ∃ p : ℕ, Nat.Prime p ∧ q = 2 * p + 1

/-- `2 * p + 1` is a safe prime iff `p` is a Sophie Germain prime. -/
theorem isSafePrime_iff (p : ℕ) : IsSafePrime (2 * p + 1) ↔ IsSophieGermain p := by
  constructor
  · rintro ⟨hq, p', hp', hEq⟩
    have hpp : p = p' := by omega
    subst hpp
    exact ⟨hp', hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, p, hp, rfl⟩

/-- Every Sophie Germain prime satisfies `2 ≤ p`. -/
theorem sg_ge_two {p : ℕ} (h : IsSophieGermain p) : 2 ≤ p :=
  h.1.two_le

/-- Every Sophie Germain prime is positive. -/
theorem sg_pos {p : ℕ} (h : IsSophieGermain p) : 0 < p :=
  h.1.pos

/-- Every Sophie Germain prime `p > 2` is odd. -/
theorem sg_odd_of_gt_two {p : ℕ} (h : IsSophieGermain p) (hp : 2 < p) : p % 2 = 1 := by
  have hne : p ≠ 2 := by omega
  rcases h.1.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hne
  · exact hodd

/-! ### 2. Modular Arithmetic Laws (`known-results.md` Lemmas 1–3) -/

/-- Lemma 1: every Sophie Germain prime `p > 3` satisfies `p ≡ 2 (mod 3)`. -/
theorem sg_mod_three {p : ℕ} (h : IsSophieGermain p) (hp : 3 < p) : p % 3 = 2 := by
  have hnot0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide) h.1).mp hd
    omega
  have hnot1 : p % 3 ≠ 1 := by
    intro h1
    have hd : 3 ∣ 2 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h3eq : 3 = 2 * p + 1 := (Nat.prime_dvd_prime_iff_eq (by decide) h.2).mp hd
    omega
  omega

/-- Every Sophie Germain prime `p > 3` satisfies `p ≡ 5 (mod 6)`. -/
theorem sg_mod_six {p : ℕ} (h : IsSophieGermain p) (hp : 3 < p) : p % 6 = 5 := by
  have h2 : p % 2 = 1 := sg_odd_of_gt_two h (by omega)
  have h3 : p % 3 = 2 := sg_mod_three h hp
  omega

/-- Every safe prime `2 * p + 1` with `p > 3` satisfies `(2 * p + 1) ≡ 11 (mod 12)`. -/
theorem safe_mod_twelve {p : ℕ} (h : IsSophieGermain p) (hp : 3 < p) :
    (2 * p + 1) % 12 = 11 := by
  have h6 : p % 6 = 5 := sg_mod_six h hp
  omega

/-- Every safe prime `q > 7` satisfies `q ≡ 11 (mod 12)`. -/
theorem isSafePrime_mod_twelve {q : ℕ} (hq : IsSafePrime q) (h7 : 7 < q) : q % 12 = 11 := by
  rcases hq with ⟨hq_prime, p, hp_prime, rfl⟩
  exact safe_mod_twelve ⟨hp_prime, hq_prime⟩ (by omega)

/-- General Lemma 2: for any odd prime `q`, if a Sophie Germain prime `p` satisfies
`p ≡ (q - 1) / 2 (mod q)`, then `2 * p + 1 = q`. -/
theorem sg_general_mod {p q : ℕ} (hp : IsSophieGermain p) (hq : Nat.Prime q) (hodd : q ≠ 2)
    (hmod : p % q = (q - 1) / 2) : 2 * p + 1 = q := by
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h1
    · exact absurd rfl hodd
    · exact h1
  have h2half : 2 * ((q - 1) / 2) + 1 = q := by omega
  have hdvd : q ∣ 2 * p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmodEq : 2 * p + 1 ≡ 2 * (p % q) + 1 [MOD q] :=
      ((Nat.mod_modEq p q).symm.mul_left 2).add_right 1
    change (2 * p + 1) % q = 0
    rw [hmodEq, hmod, h2half, Nat.mod_self]
  exact ((Nat.prime_dvd_prime_iff_eq hq hp.2).mp hdvd).symm

/-- Lemma 2 (for `q = 5`): if a Sophie Germain prime `p` satisfies `p ≡ 2 (mod 5)`, then `p = 2`. -/
theorem sg_mod_five_eq_two {p : ℕ} (h : IsSophieGermain p) (hmod : p % 5 = 2) : p = 2 := by
  have hEq := sg_general_mod h (by decide : Nat.Prime 5) (by decide) (by simpa using hmod)
  omega

/-- Lemma 3 (part 1): no Sophie Germain prime ends in the decimal digit `7`. -/
theorem sg_mod_ten_ne_seven {p : ℕ} (h : IsSophieGermain p) : p % 10 ≠ 7 := by
  intro h7
  have h5 : p % 5 = 2 := by omega
  have hp2 : p = 2 := sg_mod_five_eq_two h h5
  omega

/-- Every Sophie Germain prime `p > 5` ends in decimal digit `1`, `3`, or `9`. -/
theorem sg_mod_ten {p : ℕ} (h : IsSophieGermain p) (hp : 5 < p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 9 := by
  have h2 : p % 2 = 1 := sg_odd_of_gt_two h (by omega)
  have hnot5 : p % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h5eq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) h.1).mp hd
    omega
  have hnot7 : p % 10 ≠ 7 := sg_mod_ten_ne_seven h
  omega

/-! ### 3. Löh (1989) / Lemma 4: No Infinite Cunningham Chain of the First Kind -/

/-- The `k`-th term of the Cunningham chain of the first kind starting at `p`:
`cunningham p 0 = p`, `cunningham p (k + 1) = 2 * cunningham p k + 1`. -/
def cunningham (p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => 2 * cunningham p k + 1

/-- Closed form: `cunningham p k + 1 = 2 ^ k * (p + 1)`. -/
theorem cunningham_succ_eq (p k : ℕ) : cunningham p k + 1 = 2 ^ k * (p + 1) := by
  induction k with
  | zero => simp [cunningham]
  | succ k ih =>
    simp only [cunningham, pow_succ']
    linarith

/-- For `p > 0` and `k > 0`, `p < cunningham p k`. -/
theorem cunningham_gt_self (p k : ℕ) (hp : 0 < p) (hk : 0 < k) : p < cunningham p k := by
  have hclosed := cunningham_succ_eq p k
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  nlinarith

/-- Fermat's Little Theorem divisibility: for any odd prime `p`, `p ∣ cunningham p (p - 1)`. -/
theorem cunningham_dvd_at_pred (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    p ∣ cunningham p (p - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    exact hodd hpeq
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hcast : ((cunningham p (p - 1) + 1 : ℕ) : ZMod p) = 1 := by
    rw [cunningham_succ_eq p (p - 1)]
    push_cast
    rw [hflt, one_mul, ZMod.natCast_self, zero_add]
  have hzero : ((cunningham p (p - 1) : ℕ) : ZMod p) = 0 := by
    have h1 : ((cunningham p (p - 1) : ℕ) : ZMod p) + 1 = 1 := by simpa using hcast
    exact add_right_cancel (h1.trans (zero_add (1 : ZMod p)).symm)
  exact (ZMod.natCast_eq_zero_iff (cunningham p (p - 1)) p).mp hzero

/-- Löh (1989) / Lemma 4: for every odd prime `p`, `cunningham p (p - 1)` is composite. -/
theorem cunningham_not_prime_at_pred (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ¬ Nat.Prime (cunningham p (p - 1)) := by
  intro hprime
  have hdvd : p ∣ cunningham p (p - 1) := cunningham_dvd_at_pred p hp hodd
  have hgt : p < cunningham p (p - 1) := by
    apply cunningham_gt_self p (p - 1) hp.pos
    have := hp.two_le
    omega
  have heq : p = cunningham p (p - 1) := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
  omega

/-- No Cunningham chain of the first kind starting at an odd prime `p` can have `p` prime terms. -/
theorem cunningham_chain_bounded (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ¬ (∀ k < p, Nat.Prime (cunningham p k)) := by
  intro hall
  have hpred : p - 1 < p := Nat.sub_lt hp.pos (by omega)
  exact cunningham_not_prime_at_pred p hp hodd (hall (p - 1) hpred)

/-- The Cunningham chain starting at `2` terminates at `k = 5` (`cunningham 2 5 = 95 = 5 * 19`). -/
theorem cunningham_chain_two_not_prime_five : ¬ Nat.Prime (cunningham 2 5) := by
  have h95 : cunningham 2 5 = 95 := by decide
  rw [h95]
  decide

/-- Every Cunningham chain of the first kind starting at any prime `p` is finite. -/
theorem cunningham_chain_finite (p : ℕ) (hp : Nat.Prime p) :
    ∃ k : ℕ, ¬ Nat.Prime (cunningham p k) := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨5, cunningham_chain_two_not_prime_five⟩
  · exact ⟨p - 1, cunningham_not_prime_at_pred p hp h2⟩

/-! ### 4. Finite Sets, Counts, and Reciprocal Sums -/

/-- The finite set of Sophie Germain primes `p ≤ N`. -/
def sgFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter IsSophieGermain

/-- The count `π_{2,1}(N)` of Sophie Germain primes `p ≤ N`. -/
def sgCount (N : ℕ) : ℕ :=
  (sgFinset N).card

/-- Exact rational partial reciprocal sum `S_{2,1}(N) = ∑_{p ≤ N, p SG} 1 / p ∈ ℚ`. -/
def sgSumQ (N : ℕ) : ℚ :=
  ∑ p ∈ sgFinset N, (1 : ℚ) / p

/-- Real partial reciprocal sum `S_{2,1}(N) = ∑_{p ≤ N, p SG} 1 / p ∈ ℝ`. -/
noncomputable def sgSumR (N : ℕ) : ℝ :=
  ∑ p ∈ sgFinset N, (1 : ℝ) / p

/-- Membership characterization for `sgFinset N`. -/
theorem mem_sgFinset {N p : ℕ} : p ∈ sgFinset N ↔ p ≤ N ∧ IsSophieGermain p := by
  simp only [sgFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hle⟩, hsg⟩
    exact ⟨hle, hsg⟩
  · rintro ⟨hle, hsg⟩
    exact ⟨⟨sg_pos hsg, hle⟩, hsg⟩

/-- `sgFinset` is monotone in `N`. -/
theorem sgFinset_mono {M N : ℕ} (h : M ≤ N) : sgFinset M ⊆ sgFinset N := by
  intro p hp
  rw [mem_sgFinset] at hp ⊢
  exact ⟨le_trans hp.1 h, hp.2⟩

/-- `sgCount` is monotone in `N`. -/
theorem sgCount_mono {M N : ℕ} (h : M ≤ N) : sgCount M ≤ sgCount N :=
  Finset.card_le_card (sgFinset_mono h)

/-- Step recurrence for `sgFinset (n + 1)`. -/
theorem sgFinset_succ (n : ℕ) :
    sgFinset (n + 1) =
      if IsSophieGermain (n + 1) then insert (n + 1) (sgFinset n) else sgFinset n := by
  split_ifs with hsg
  · ext p
    simp only [mem_sgFinset, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hp⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hp⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hle, hp⟩)
      · exact ⟨le_rfl, hsg⟩
      · exact ⟨Nat.le_succ_of_le hle, hp⟩
  · ext p
    simp only [mem_sgFinset]
    constructor
    · rintro ⟨hle, hp⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact ⟨Nat.lt_succ_iff.mp hlt, hp⟩
      · exact absurd hp hsg
    · rintro ⟨hle, hp⟩
      exact ⟨Nat.le_succ_of_le hle, hp⟩

/-- Step recurrence for `sgCount (n + 1)`. -/
theorem sgCount_succ (n : ℕ) :
    sgCount (n + 1) = sgCount n + if IsSophieGermain (n + 1) then 1 else 0 := by
  unfold sgCount
  rw [sgFinset_succ]
  split_ifs with hsg
  · have hnot : n + 1 ∉ sgFinset n := by
      rw [mem_sgFinset]
      omega
    rw [Finset.card_insert_of_notMem hnot]
  · simp

/-- Step recurrence for `sgSumR (n + 1)`. -/
theorem sgSumR_succ (n : ℕ) :
    sgSumR (n + 1) =
      sgSumR n + if IsSophieGermain (n + 1) then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold sgSumR
  rw [sgFinset_succ]
  split_ifs with hsg
  · have hnot : n + 1 ∉ sgFinset n := by
      rw [mem_sgFinset]
      omega
    rw [Finset.sum_insert hnot, add_comm]
  · simp

/-- Real partial sum `sgSumR N` equals the cast of `sgSumQ N`. -/
theorem sgSumR_eq_cast_sgSumQ (N : ℕ) : sgSumR N = ((sgSumQ N : ℚ) : ℝ) := by
  unfold sgSumR sgSumQ
  push_cast
  rfl

/-- `2` is a Sophie Germain prime. -/
theorem isSG_2 : IsSophieGermain 2 := by
  exact ⟨by decide, by decide⟩

/-- `11` is a Sophie Germain prime (`2 * 11 + 1 = 23`). -/
theorem isSG_11 : IsSophieGermain 11 := by
  exact ⟨by decide, by decide⟩

/-- Hand-check false variant (`charter.md`): `7` is not a Sophie Germain prime (`15 = 3 * 5`). -/
theorem not_sg_7 : ¬ IsSophieGermain 7 := by
  intro h
  have h15 : ¬ Nat.Prime 15 := by decide
  exact h15 h.2

/-- Hand-check false variant (`charter.md`): `13` is not a Sophie Germain prime (`27 = 3^3`). -/
theorem not_sg_13 : ¬ IsSophieGermain 13 := by
  intro h
  have h27 : ¬ Nat.Prime 27 := by decide
  exact h27 h.2

/-- For `N ≥ 2`, `2 ∈ sgFinset N` and `1 ≤ sgCount N`. -/
theorem two_mem_sgFinset {N : ℕ} (hN : 2 ≤ N) : 2 ∈ sgFinset N := by
  rw [mem_sgFinset]
  exact ⟨hN, isSG_2⟩

/-- For `N ≥ 2`, `1 ≤ sgCount N`. -/
theorem sgCount_pos_of_ge_two {N : ℕ} (hN : 2 ≤ N) : 1 ≤ sgCount N :=
  Finset.card_pos.mpr ⟨2, two_mem_sgFinset hN⟩

/-! ### 5. Fast Verified Kernel Primality Checker and Exact Counts to `1000` -/

/-- Structural trial-division helper checking that no odd `d + 2*j` with `(d + 2*j)^2 ≤ n`
divides `n`, using explicit `fuel`. -/
def noOddDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d = 0 then false
    else noOddDivAux fuel n (d + 2)

/-- Fast verified kernel primality checker via trial division up to `√n` (uses `n` as structural
fuel, stopping immediately once `d * d > n`). -/
def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noOddDivAux n n 3

/-- Loop invariant for `noOddDivAux`. -/
theorem noOddDivAux_eq_true_iff :
    ∀ (fuel n d : ℕ), d % 2 = 1 → 3 ≤ d → Nat.sqrt n < d + 2 * fuel →
      (noOddDivAux fuel n d = true ↔ ∀ m, d ≤ m → m * m ≤ n → m % 2 = 1 → ¬ m ∣ n)
  | 0, n, d, _, _, hbound => by
    simp only [noOddDivAux, true_iff]
    intro m hdm hmsq _ _
    have hle : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr hmsq
    omega
  | fuel + 1, n, d, hdodd, hd3, hbound => by
    unfold noOddDivAux
    split_ifs with hgt hdvd
    · simp only [true_iff]
      intro m hdm hmsq _ _
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, by omega, hdodd, Nat.dvd_of_mod_eq_zero hdvd⟩
    · have ih := noOddDivAux_eq_true_iff fuel n (d + 2) (by omega) (by omega) (by omega)
      rw [ih]
      constructor
      · intro h m hdm hmsq hmodd hmdvd
        by_cases hmeq : m = d
        · subst hmeq
          exact hdvd (Nat.mod_eq_zero_of_dvd hmdvd)
        · have hge : d + 2 ≤ m := by omega
          exact h m hge hmsq hmodd hmdvd
      · intro h m hdm hmsq hmodd hmdvd
        exact h m (by omega) hmsq hmodd hmdvd

/-- Soundness and completeness of `isPrimeFast`. -/
theorem isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ Nat.Prime n := by
  unfold isPrimeFast
  split_ifs with hlt h2 heven
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst h2
    simp [Nat.prime_two]
  · simp only [false_iff]
    intro hp
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  · have hsqrt : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    rw [noOddDivAux_eq_true_iff n n 3 (by decide) (by decide) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro hno
      refine ⟨by omega, ?_⟩
      intro m hm2 hmlt hmdvd
      have hm_le_or : m * m ≤ n ∨ (n / m) * (n / m) ≤ n := by
        by_cases hsq : m * m ≤ n
        · exact Or.inl hsq
        · right
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmdvd
          have hle : n / m ≤ m := by nlinarith
          nlinarith
      rcases hm_le_or with hsq | hsq
      · have hodd : m % 2 = 1 := by
          by_contra h0
          have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
          exact heven (Nat.mod_eq_zero_of_dvd (dvd_trans h2m hmdvd))
        exact hno m (by omega) hsq hodd hmdvd
      · set k := n / m
        have hkdvd : k ∣ n := Nat.div_dvd_of_dvd hmdvd
        have hmul : m * k = n := Nat.mul_div_cancel' hmdvd
        have hk2 : 2 ≤ k := by nlinarith
        have hodd : k % 2 = 1 := by
          by_contra h0
          have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          exact heven (Nat.mod_eq_zero_of_dvd (dvd_trans h2k hkdvd))
        exact hno k (by omega) hsq hodd hkdvd
    · rintro ⟨_, hno⟩ m hm3 hmsq _ hmdvd
      have hmlt : m < n := by nlinarith
      exact hno m (by omega) hmlt hmdvd

/-- Fast verified kernel check for `IsSophieGermain p`. -/
def isSGFast (p : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast (2 * p + 1)

/-- Soundness and completeness of `isSGFast`. -/
theorem isSGFast_iff (p : ℕ) : isSGFast p = true ↔ IsSophieGermain p := by
  simp only [isSGFast, Bool.and_eq_true, isPrimeFast_iff, IsSophieGermain]

/-- Divide-and-conquer binary-tree kernel counter of Sophie Germain primes in `[lo, lo + 2^k)`
that also satisfy `1 ≤ p ≤ N`. Depth is `k` (only 10 for `N = 1000`). -/
def sgCountPow2Le (N : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if decide (1 ≤ lo ∧ lo ≤ N) && isSGFast lo then 1 else 0
  | k + 1, lo => sgCountPow2Le N k lo + sgCountPow2Le N k (lo + 2 ^ k)

/-- Soundness of `sgCountPow2Le`: equals the filtered cardinality on `[lo, lo + 2^k)`. -/
theorem sgCountPow2Le_eq (N : ℕ) :
    ∀ (k lo : ℕ),
      sgCountPow2Le N k lo =
        ((Finset.Ico lo (lo + 2 ^ k)).filter (fun p => 1 ≤ p ∧ p ≤ N ∧ IsSophieGermain p)).card
  | 0, lo => by
    simp only [sgCountPow2Le, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases h : 1 ≤ lo ∧ lo ≤ N ∧ IsSophieGermain lo
    · have h2 : isSGFast lo = true := (isSGFast_iff lo).mpr h.2.2
      simp [h, h2]
    · have hcond : ¬ ((1 ≤ lo ∧ lo ≤ N) ∧ isSGFast lo = true) := by
        intro hc
        exact h ⟨hc.1.1, hc.1.2, (isSGFast_iff lo).mp hc.2⟩
      simp [h, hcond]
  | k + 1, lo => by
    rw [sgCountPow2Le, sgCountPow2Le_eq N k lo, sgCountPow2Le_eq N k (lo + 2 ^ k)]
    have hsplit : Finset.Ico lo (lo + 2 ^ (k + 1)) =
        Finset.Ico lo (lo + 2 ^ k) ∪ Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k) := by
      have hpow : lo + 2 ^ (k + 1) = lo + 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      rw [hpow]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    have hdisj : Disjoint
        ((Finset.Ico lo (lo + 2 ^ k)).filter (fun p => 1 ≤ p ∧ p ≤ N ∧ IsSophieGermain p))
        ((Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k)).filter
          (fun p => 1 ≤ p ∧ p ≤ N ∧ IsSophieGermain p)) := by
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

/-- When `N < 2 ^ k`, `sgCountPow2Le N k 0 = sgCount N`. -/
theorem sgCountPow2Le_eq_sgCount {N k : ℕ} (hNk : N < 2 ^ k) :
    sgCountPow2Le N k 0 = sgCount N := by
  rw [sgCountPow2Le_eq]
  unfold sgCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, zero_add, mem_sgFinset]
  constructor
  · rintro ⟨_, _, hle, hsg⟩
    exact ⟨hle, hsg⟩
  · rintro ⟨hle, hsg⟩
    exact ⟨⟨Nat.zero_le p, lt_of_le_of_lt hle hNk⟩, sg_pos hsg, hle, hsg⟩

/-- Fast structural kernel list of Sophie Germain primes `≤ N` (in descending order). -/
def sgListFast : ℕ → List ℕ
  | 0 => []
  | n + 1 => if isSGFast (n + 1) then (n + 1) :: sgListFast n else sgListFast n

/-- Membership characterization of `sgListFast N`. -/
theorem mem_sgListFast {N p : ℕ} : p ∈ sgListFast N ↔ p ∈ sgFinset N := by
  induction N with
  | zero =>
    simp [sgListFast, mem_sgFinset]
    intro h0 hsg
    have := sg_pos hsg
    omega
  | succ n ih =>
    rw [sgListFast, sgFinset_succ]
    by_cases h : IsSophieGermain (n + 1)
    · have hf : isSGFast (n + 1) = true := (isSGFast_iff (n + 1)).mpr h
      simp [h, hf, ih]
    · have hf : isSGFast (n + 1) = false := by
        cases hval : isSGFast (n + 1)
        · rfl
        · exact absurd ((isSGFast_iff (n + 1)).mp hval) h
      simp [h, hf, ih]

/-- `sgFinset N` equals `(sgListFast N).toFinset`. -/
theorem sgFinset_eq_toFinset_sgListFast (N : ℕ) : sgFinset N = (sgListFast N).toFinset := by
  ext p
  rw [List.mem_toFinset, mem_sgListFast]

/-- Exact Sophie Germain primes `≤ 10`: `{2, 3, 5}`. -/
theorem sgFinset_10 : sgFinset 10 = {2, 3, 5} := by
  rw [sgFinset_eq_toFinset_sgListFast]
  decide

/-- Exact count `π_{2,1}(10) = 3` (OEIS A092816). -/
theorem sgCount_10 : sgCount 10 = 3 := by
  rw [← sgCountPow2Le_eq_sgCount (k := 4) (by decide)]
  decide

/-- Exact Sophie Germain primes `≤ 100` (`charter.md` Plant P1). -/
theorem sgFinset_100 : sgFinset 100 = {2, 3, 5, 11, 23, 29, 41, 53, 83, 89} := by
  rw [sgFinset_eq_toFinset_sgListFast]
  decide

/-- Exact count `π_{2,1}(100) = 10` (`charter.md` Plant P1). -/
theorem sgCount_100 : sgCount 100 = 10 := by
  rw [← sgCountPow2Le_eq_sgCount (k := 7) (by decide)]
  decide

/-- Exact rational enclosure of `S_{2,1}(100)` matching `closeout.md` (`1.26874575999...`). -/
theorem sgSumQ_100_enclosure :
    (126874575999 : ℚ) / 10 ^ 11 < sgSumQ 100 ∧ sgSumQ 100 < (126874576000 : ℚ) / 10 ^ 11 := by
  unfold sgSumQ
  rw [sgFinset_100]
  norm_num

/-- Exact count `π_{2,1}(1000) = 37` (`charter.md` Plant P2, pure kernel, zero `native_decide`). -/
theorem sgCount_1000 : sgCount 1000 = 37 := by
  rw [← sgCountPow2Le_eq_sgCount (k := 10) (by decide)]
  decide

/-! ### 6. Pure-Kernel Pratt Primality Engine and the `10^14` Record Checkpoint -/

/-- Tail-recursive binary modular exponentiation, structurally recursive on `k : ℕ`. -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | k + 1, acc, base, exp, m =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      modPowAux k acc' ((base * base) % m) (exp / 2) m

/-- Binary modular exponentiation with explicit step bound `fuel`. -/
def modPowFuel (fuel a e m : ℕ) : ℕ :=
  modPowAux fuel (1 % m) (a % m) e m

/-- Unconditional binary modular exponentiation `a ^ e % m`. -/
def modPow (a e m : ℕ) : ℕ :=
  modPowFuel (Nat.log2 e + 1) a e m

/-- Loop invariant for `modPowAux`. -/
theorem modPowAux_eq : ∀ (k acc base exp m : ℕ),
    exp < 2 ^ k →
    modPowAux k (acc % m) base exp m = (acc * base ^ exp) % m
  | 0, acc, base, exp, m, hexp => by
    have h0 : exp = 0 := by simpa using hexp
    subst h0
    simp [modPowAux]
  | k + 1, acc, base, exp, m, hexp => by
    unfold modPowAux
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      have hacc : (acc % m * base) % m = (acc * base) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, modPowAux_eq k (acc * base) ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
      congr 1
      calc
        acc * base * (base * base) ^ (exp / 2)
            = acc * base * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * (base ^ (2 * (exp / 2)) * base) := by ring
        _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [← pow_succ]
        _ = acc * base ^ exp := by rw [← hexp_eq]
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      rw [modPowAux_eq k acc ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) := by omega
      congr 1
      calc
        acc * (base * base) ^ (exp / 2)
            = acc * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ exp := by rw [← hexp_eq]

/-- Correctness of `modPowFuel` whenever `e < 2 ^ fuel`. -/
theorem modPowFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  unfold modPowFuel
  rw [modPowAux_eq fuel 1 (a % m) e m he, one_mul, ← Nat.pow_mod]

/-- Every `e : ℕ` satisfies `e < 2 ^ (Nat.log2 e + 1)`. -/
theorem lt_two_pow_log2_succ (e : ℕ) : e < 2 ^ (Nat.log2 e + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e

/-- Unconditional correctness of `modPow`. -/
theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m :=
  modPowFuel_eq (Nat.log2 e + 1) a e m (lt_two_pow_log2_succ e)

/-- Bridge between `(a : ZMod p) ^ e = 1` and `a ^ e % p = 1` for `1 < p`. -/
theorem zmod_pow_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ a ^ e % p = 1
  rw [Nat.mod_eq_of_lt hp]

/-- If a prime `q` divides the product of a list of primes `fs`, then `q ∈ fs`. -/
theorem mem_of_prime_dvd_list_prod {q : ℕ} {fs : List ℕ}
    (hq : Nat.Prime q) (hprime : ∀ r ∈ fs, Nat.Prime r) (hdvd : q ∣ fs.prod) :
    q ∈ fs := by
  induction fs with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | cons r rs ih =>
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hr : Nat.Prime r := hprime r (by simp)
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      simp [heq]
    · have hmem : q ∈ rs := ih (fun x hx => hprime x (by simp [hx])) hqrs
      simp [hmem]

/-- Soundness of a Pratt primality certificate via Mathlib's `lucas_primality`. -/
theorem prime_of_pratt (p a fuel : ℕ) (fs : List ℕ)
    (hp : 2 ≤ p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hprod : fs.prod = p - 1)
    (hprime : ∀ q ∈ fs, Nat.Prime q)
    (hfermat : modPowFuel fuel a (p - 1) p = 1)
    (horder : ∀ q ∈ fs, modPowFuel fuel a ((p - 1) / q) p ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [zmod_pow_eq_one_iff (by omega), ← modPowFuel_eq fuel a (p - 1) p hfuel]
    exact hfermat
  · intro q hq hqd
    have hqmem : q ∈ fs := mem_of_prime_dvd_list_prod hq hprime (hprod ▸ hqd)
    have hlt : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [ne_eq, zmod_pow_eq_one_iff (by omega), ← modPowFuel_eq fuel a ((p - 1) / q) p hlt]
    exact horder q hqmem

/-- Primality of `21529` via Pratt certificate `(a = 11, 21528 = 2^3 * 3^2 * 13 * 23)`. -/
theorem prime_21529 : Nat.Prime 21529 := by
  refine prime_of_pratt 21529 11 15 [2, 2, 2, 3, 3, 13, 23]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (isPrimeFast_iff _).mp (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Primality of `387721` via Pratt certificate `(a = 37, 387720 = 2^3 * 3^3 * 5 * 359)`. -/
theorem prime_387721 : Nat.Prime 387721 := by
  refine prime_of_pratt 387721 37 19 [2, 2, 2, 3, 3, 3, 5, 359]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (isPrimeFast_iff _).mp (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Unconditional Pratt primality proof of `p = 99,999,999,999,821`
(`p - 1 = 2^2 * 5 * 599 * 21529 * 387721`, primitive root `a = 3`). -/
theorem prime_99999999999821 : Nat.Prime 99999999999821 := by
  refine prime_of_pratt 99999999999821 3 47 [2, 2, 5, 599, 21529, 387721]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact (isPrimeFast_iff 5).mp (by decide)
    · exact (isPrimeFast_iff 599).mp (by decide)
    · exact prime_21529
    · exact prime_387721
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Unconditional Pratt primality proof of the safe prime `2 * 99999999999821 + 1 = 199999999999643`
(`q - 1 = 2 * 99999999999821`, primitive root `a = 2`). -/
theorem prime_199999999999643 : Nat.Prime 199999999999643 := by
  refine prime_of_pratt 199999999999643 2 48 [2, 99999999999821]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Nat.prime_two
    · exact prime_99999999999821
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide

/-- Unconditional certification of the `10^14` record checkpoint (`t2-1-reading.md` §2):
`99,999,999,999,821` is a Sophie Germain prime `≤ 10 ^ 14`. -/
theorem isSophieGermain_99999999999821 :
    IsSophieGermain 99999999999821 ∧ 99999999999821 ≤ 10 ^ 14 :=
  ⟨⟨prime_99999999999821, prime_199999999999643⟩, by decide⟩

/-- Witness checker proving that a single candidate `n` is not Sophie Germain because `d` is a
proper factor of `n` (when `onSafe = false`) or of `2 * n + 1` (when `onSafe = true`). -/
def checkNotSGWitness (n : ℕ) (onSafe : Bool) (d : ℕ) : Bool :=
  let target := if onSafe then 2 * n + 1 else n
  decide (1 < d ∧ d < target ∧ target % d = 0)

/-- Soundness of `checkNotSGWitness`. -/
theorem checkNotSGWitness_sound {n : ℕ} {onSafe : Bool} {d : ℕ}
    (h : checkNotSGWitness n onSafe d = true) : ¬ IsSophieGermain n := by
  unfold checkNotSGWitness at h
  cases onSafe
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    rcases h with ⟨hd1, hdlt, hmod⟩
    intro hsg
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hsg.1.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  · simp only [↓reduceIte, decide_eq_true_eq] at h
    rcases h with ⟨hd1, hdlt, hmod⟩
    intro hsg
    have hdvd : d ∣ 2 * n + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hsg.2.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- List of 29 compositeness witnesses `(onSafe, d)` for `n_k = 99999999999821 + 6 * (k + 1)`
(`k = 0, …, 28`), covering all `n ≡ 5 (mod 6)` in `(99999999999821, 10^14]`. -/
def gap14Witnesses : List (Bool × ℕ) :=
  [ (true, 5), (true, 7), (true, 11), (false, 5), (false, 7),
    (true, 5), (true, 31), (true, 103), (false, 5), (true, 17),
    (true, 5), (false, 7), (true, 29), (false, 5), (false, 11),
    (true, 5), (true, 13763), (true, 641), (false, 5), (false, 17),
    (true, 5), (true, 23), (true, 7), (false, 5), (true, 11),
    (true, 5), (true, 17), (true, 1217), (false, 5) ]

/-- Recursively verifies a list of witnesses for `base + 6 * (i + 1)`. -/
def checkGapList (base : ℕ) : ℕ → List (Bool × ℕ) → Bool
  | _, [] => true
  | i, (onSafe, d) :: rest =>
    checkNotSGWitness (base + 6 * (i + 1)) onSafe d && checkGapList base (i + 1) rest

/-- Soundness of `checkGapList`: every covered index `j < ws.length` yields a non-SG number. -/
theorem checkGapList_sound (base : ℕ) :
    ∀ (i : ℕ) (ws : List (Bool × ℕ)), checkGapList base i ws = true →
      ∀ j < ws.length, ¬ IsSophieGermain (base + 6 * (i + j + 1))
  | _, [], _, j, hj => by simp at hj
  | i, (onSafe, d) :: rest, hok, j, hj => by
    simp only [checkGapList, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simpa using checkNotSGWitness_sound hok.1
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      have hrec := checkGapList_sound base (i + 1) rest hok.2 j' hj'
      have hidx : base + 6 * (i + 1 + j' + 1) = base + 6 * (i + (j' + 1) + 1) := by omega
      rwa [hidx] at hrec

/-- Unconditional gap closure (`t2-1-reading.md` §2): no integer strictly between
`99,999,999,999,821` and `10 ^ 14` is a Sophie Germain prime. Thus `99,999,999,999,821` is
the exact largest Sophie Germain prime `≤ 10 ^ 14`. -/
theorem largest_sg_le_10_pow_14 :
    ∀ n : ℕ, 99999999999821 < n → n ≤ 10 ^ 14 → ¬ IsSophieGermain n := by
  intro n hgt hle hsg
  have hmod6 : n % 6 = 5 := sg_mod_six hsg (by omega)
  have hbase_mod : 99999999999821 % 6 = 5 := by decide
  have hdiff_mod : (n - 99999999999821) % 6 = 0 := by omega
  set k := (n - 99999999999821) / 6
  have hkpos : 1 ≤ k := by omega
  have hk_le : k ≤ 29 := by omega
  have hn_eq : n = 99999999999821 + 6 * (0 + (k - 1) + 1) := by omega
  have hcheck : checkGapList 99999999999821 0 gap14Witnesses = true := by decide
  have hnot := checkGapList_sound 99999999999821 0 gap14Witnesses hcheck (k - 1) (by
    change k - 1 < 29
    omega)
  rw [← hn_eq] at hnot
  exact hnot hsg

end SophieGermainBrun
