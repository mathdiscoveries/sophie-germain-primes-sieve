# Phase 1 strictly blind reading: `SophieGermainBrunChallenge` (module `Challenge`)

Seat: lean-backtranslator-blind · model `claude-opus-5-5` · family anthropic · harness claude.
Input: `fidelity-packet.json` only. No paper, ledger, doc comments or proofs were consulted.

## 1. Packet identity and coverage

- Canonical JSON SHA-256 (sorted keys, `(",",":")` separators, `ensure_ascii=False`):
  `034af4cc6256a5a1ad739f372f1759cfe75e25b6f8826435575a6e5c284faee0` (recomputed in the seat, matches).
- Raw file SHA-256: `8a22f529e0d26323311a3a51d0a3bfc25afae2b1d29da45bf9d5cf83f33ddd7f` (recomputed, matches).
- Counts: **22** definitions/instances, **9** theorems, **27** kernel footgun entries.
- `backtranslation.json` was written first and checked by script: schema_version 1, `packet_sha256` equal
  to the canonical hash, exactly the 22 definition names and the 9 theorem names, non-empty English for each,
  no forbidden strings.

## 2. Definitions and instances (22)

Notation: ℕ, ℚ, ℝ; `(x : ℝ)` marks `Nat.cast : ℕ → ℝ` or `Rat.cast : ℚ → ℝ` as recorded in `cast_targets`.

**Constants**
- `W : ℕ := 2 ^ 96` = 79228162514264337593543950336.
- `SF14 : ℕ := 118281116957155007512238473743`.
- `SC14 : ℕ := 118281116957155007645060789394`.
- `cRV : ℚ := 16 * (66016181584686957393 / 10 ^ 20)` (exact ℚ division) = 66016181584686957393/6250000000000000000
  = 10.56258905354991318288 exactly. Observation only, not used in the reading: 0.66016181584686957393 agrees
  numerically to 20 decimals with the Hardy–Littlewood twin-prime constant.
- `ptA6 : ℚ := 872606 / 100000` = 8.72606; `ptA7 : ℚ := -813199 / 100000` = −8.13199;
  `ptA8 : ℚ := 2226755 / 100` = 22267.55; `ptA9 : ℚ := 276336 / 10000` = 2.76336. All are exact ℚ divisions.
- `rvRowsQ : List (ℕ × ℚ)`, 22 pairs (L, B) in this order:
  (24, 0.97), (25, 2.31), (26, 3.40), (27, 4.28), (28, 5.00), (29, 5.58), (31, 6.45), (34, 7.24), (36, 7.56),
  (42, 8.04), (44, 8.11), (48, 8.2054 = 82054/10000), (60, 8.302 = 8302/1000), (82, 8.3503), (100, 8.3708),
  (127, 8.3905), (147, 8.4004), (174, 8.4102), (214, 8.4201), (278, 8.4301), (396, 8.44004 = 844004/100000),
  (690, 8.45001 = 845001/100000). L and B are both strictly increasing (checked).

**Sophie Germain objects**
- `IsSophieGermain : ℕ → Prop`, `p ↦ Nat.Prime p ∧ Nat.Prime (2 * p + 1)` (ℕ arithmetic, no truncation).
- `instDecidablePredIsSophieGermain`: decides it as `decide (Nat.Prime p) && decide (Nat.Prime (2 * p + 1))`
  (reflection proof elided). It adds computation only, no mathematical content.
- `sgFinset N := Finset.filter IsSophieGermain (Finset.Icc 1 N)`, the set of p ∈ [1, N] with p and 2p+1
  prime. It is empty for N ≤ 1 and contains 2 for every N ≥ 2 (5 is prime).
- `sgCount N := (sgFinset N).card`.
- `sgSumR N := ∑ p ∈ sgFinset N, 1 / (p : ℝ)`, using real division. 0 ∉ sgFinset N, so no 1/0.
- `sgTerm p := if IsSophieGermain p then 1 / (p : ℝ) else 0`. sgTerm 0 = 0, so the 1/0 junk value is
  never used, and every term is ≥ 0.
- `S21 : ℝ := ∑' p : ℕ, sgTerm p` (`tsum`). **Junk value:** `tsum` is 0 when the family is not summable,
  so S21 is the true sum only under `Summable sgTerm`. The packet gives summability only conditionally
  (`summable_sgTerm`, under `KlyveSieveSegmentsHyp`).

**Fixed-point sums (ℕ)**
- `sumFloor S := ∑ p ∈ S, W / p`, using ℕ floor division: ⌊2^96/p⌋ for p ≥ 1, and 0 for p = 0.
- `sumCeil S := ∑ p ∈ S, (W + p - 1) / p`, using ℕ truncating subtraction and ℕ floor division. Because
  W ≥ 1, `W + p - 1` never truncates, so each term is ⌈2^96/p⌉ for p ≥ 1, and (W−1)/0 = 0 for p = 0.
  The ceiling term equals the floor term exactly when p ∣ 2^96 (among primes, only p = 2) and exceeds it
  by 1 otherwise.

**The three hypothesis predicates (Prop, not proved, taken as binders)**
- `CertifiedSieveSums14Hyp`: `sumFloor (sgFinset (10^14)) = SF14 ∧ sumCeil (sgFinset (10^14)) = SC14`.
  It is a closed, finite, decidable-in-principle ℕ statement, with no reals and no junk values.
- `KlyveSieveSegmentsHyp`: ∀ L : ℕ, ∀ B : ℚ, (L, B) ∈ rvRowsQ → ∀ M y : ℕ, (L : ℝ) ≤ Real.log (y : ℝ) →
  (sgCount (M+y) : ℝ) − (sgCount M : ℝ) ≤ (cRV : ℝ)·(y : ℝ) / (Real.log y · ((B : ℝ) + Real.log y)) + 2·√(y : ℝ).
  The subtraction is ℝ subtraction of casts, so there is no ℕ truncation. Its value is #{p Sophie Germain :
  M < p ≤ M+y}. The bound is uniform in M ≥ 0, and each of the 22 rows is a separate conjunct. Because
  L ≥ 24, the hypothesis forces log y ≥ 24, so y ≥ e^24 ≈ 2.65·10^10. The denominator is then > 0
  (B ≥ 0.97), and no `Real.log`, `Real.sqrt` or division-by-zero junk value is reachable.
- `PlattTrudgianHypH`: ∀ M y : ℕ, 24 ≤ Real.log (y : ℝ) → (sgCount (M+y) : ℝ) − (sgCount M : ℝ) ≤
  (cRV : ℝ)·(y : ℝ) / (Real.log y · (ptF (y : ℝ) + Real.log y)) + 2·√(y : ℝ). It has the same shape as a
  row, with the threshold 24 and B replaced by the y-dependent ptF(y) ≥ 0. The denominator is positive,
  and no junk value is reachable.

**`ptF : ℝ → ℝ`**
`ptF x = max 0 (ptA6 + ptA7 / log x − ptA8 / (x ^ (1/5) · log x) − ptA9 / (√x · log x))`, with all
constants cast ℚ → ℝ, i.e. max(0, 8.72606 − 8.13199/log x − 22267.55/(x^{1/5} log x) − 2.76336/(√x log x)).

*Exponent check.* The pretty-printed term carries no type ascription on `1 / 5`. The packet's ptF
footgun entry lists only `HDiv.hDiv at Real`, with no `HDiv.hDiv at Nat`, and the same detector does
report `HDiv.hDiv at Nat` for `sumFloor`/`sumCeil`. I therefore read `1 / 5` as the real 0.2 and
`x ^ (1/5)` as the real power, i.e. the fifth root for x > 0. Under the alternative (ℕ, 1/5 = 0,
x^0 = 1), ptF would be 0 for all log x below ≈ 2552, which the seat computed (table in §5). Junk-value
domains (log x = 0 at x ∈ {−1, 0, 1}, giving ptF = 8.72606; √ and real powers of negatives) are never
used, because ptF is applied only at natural y with log y ≥ 24.

## 3. Theorems (9)

Each "→" is an unnamed hypothesis binder. Numerals in ℝ-comparisons are real divisions (packet footguns).

| Theorem | External hypotheses | Statement (literal) |
|---|---|---|
| `fixed_point_enclosure` | **none** | ∀ N : ℕ, 2 ≤ N → (sumFloor(sgFinset N) : ℝ)/(W : ℝ) **≤** sgSumR N ∧ sgSumR N **≤** (sumCeil(sgFinset N) : ℝ)/(W : ℝ) ∧ sumCeil(sgFinset N) − sumFloor(sgFinset N) = sgCount N − 1 (both ℕ subtractions) |
| `partial_sum_10_14` | CertifiedSieveSums14Hyp | sgCount(10^14) = 132822315652 ∧ (Nat.Prime 99999999999821 ∧ Nat.Prime 199999999999643) ∧ (∀ n, 99999999999821 < n → n ≤ 10^14 → ¬IsSophieGermain n) ∧ 1.4929175838939786984992 **≤** sgSumR(10^14) **≤** 1.4929175838939787001757 |
| `summable_sgTerm` | KlyveSieveSegmentsHyp | Summable sgTerm |
| `tail_landed` | Certified, Klyve | S21 − sgSumR(10^14) **≤** 2919024432/10^10 = 0.2919024432 |
| `tail_shift1` | Certified, Klyve | S21 − sgSumR(10^14) **≤** 0.2855498448 |
| `tail_stacked` | Certified, Klyve, **PlattTrudgian** | S21 − sgSumR(10^14) **≤** 0.2838126177 |
| `enclosure_landed` | Certified, Klyve | (1.4929175 **<** S21 ∧ S21 **<** 1.7848201) ∧ 1.4929 **<** S21 ∧ S21 **<** 1.7849 |
| `enclosure_shift1` | Certified, Klyve | (1.4929175 < S21 ∧ S21 < 1.7784675) ∧ 1.4929 < S21 ∧ S21 < 1.7785 |
| `enclosure_stacked` | Certified, Klyve, **PlattTrudgian** | (1.4929175 < S21 ∧ S21 < 1.7767303) ∧ 1.4929 < S21 ∧ S21 < 1.7768 |

Notes for each theorem:
- `fixed_point_enclosure` is the only fully unconditional result. Its ℕ subtractions do not truncate for
  N ≥ 2, because sumCeil ≥ sumFloor termwise and sgCount N ≥ 1 (2 ∈ sgFinset N). For N ≤ 1 every
  conjunct would hold trivially (empty set, all sides 0, and 0 = 0 − 1 = 0 by truncation). Read: the sum
  lies in [sumFloor/2^96, sumCeil/2^96], and the gap equals the number of odd Sophie Germain primes ≤ N.
- `partial_sum_10_14`: the primality conjunct and the "no Sophie Germain n in (99999999999821, 10^14]"
  conjunct say 99999999999821 is the largest Sophie Germain prime ≤ 10^14. Both are closed, decidable
  facts that do not need the hypothesis (the seat confirmed them, §5). The count and the 10^-22 bounds
  are where CertifiedSieveSums14Hyp is used.
- Every statement about S21 (three enclosures, three tails) assumes KlyveSieveSegmentsHyp, the same
  hypothesis from which `summable_sgTerm` concludes summability. Under it S21 is the genuine sum, not the
  `tsum` junk value 0. The enclosure lower bounds (> 1.49) would also exclude S21 = 0 directly.
- Only `tail_stacked` and `enclosure_stacked` take `PlattTrudgianHypH`.
- In each enclosure, the second pair of inequalities (4-decimal) is implied by the first (7-decimal).
  `*_shift1` has the same hypotheses as `*_landed` with tighter constants, so it implies `*_landed`.

## 4. The 27 kernel footgun entries

| # | Declaration | Kind / details | Assessment |
|---|---|---|---|
| 1 | KlyveSieveSegmentsHyp | division_operator, ℝ | Denominator log y·(B + log y) > 0 whenever the guard L ≤ log y (L ≥ 24) holds. Benign. |
| 2 | KlyveSieveSegmentsHyp | junk_value_api: Real.log, Real.sqrt | Arguments are naturals y ≥ e^24. log and √ take their true values. Benign. |
| 3 | PlattTrudgianHypH | division_operator, ℝ | Denominator log y·(ptF y + log y) ≥ 24·24 > 0. Benign. |
| 4 | PlattTrudgianHypH | junk_value_api: Real.log, Real.sqrt | Same domain y ≥ e^24. Benign. |
| 5 | S21 | junk_value_api: tsum | **Real risk**: S21 = 0 if not summable. Mitigated, since every theorem that mentions S21 assumes KlyveSieveSegmentsHyp, which gives `Summable sgTerm`. Summability is not unconditional in the packet. |
| 6 | cRV | division_operator, ℚ | Exact rational. Benign. |
| 7–9 | enclosure_landed / shift1 / stacked | division_operator, ℝ | Real division of numeral constants by 10^7 and 10^4. Exact decimals. Benign. |
| 10 | fixed_point_enclosure | division_operator, ℝ | Division by (W : ℝ) = 2^96 ≠ 0. Benign. |
| 11 | fixed_point_enclosure | nat_truncating_sub | sumCeil − sumFloor ≥ 0 termwise, and sgCount N − 1 with sgCount N ≥ 1 for N ≥ 2. No truncation. Benign. |
| 12 | partial_sum_10_14 | division_operator, ℝ | Numerals over 10^22. Benign. |
| 13–16 | ptA6, ptA7, ptA8, ptA9 | division_operator, ℚ | Exact rationals (ptA7 negative). Benign. |
| 17 | ptF | division_operator, ℝ | log x = 0 only at x ∈ {−1, 0, 1}, never used (log y ≥ 24). The absence of an "at Nat" entry is the evidence that `1/5` is the real 0.2. |
| 18 | ptF | junk_value_api: Real.log, Real.sqrt | Benign on the domain used. The detector does not list the real power `x ^ (1/5)`. For x > 0 it is the ordinary fifth root. |
| 19 | rvRowsQ | division_operator, ℚ | Exact rationals. Benign. |
| 20 | sgSumR | division_operator, ℝ | 1/p with p ≥ 1 on sgFinset. Benign. |
| 21 | sgTerm | division_operator, ℝ | 1/p only when p is prime (p ≥ 2). Benign. |
| 22 | sumCeil | division_operator, ℕ | Floor division is intended: (W+p−1)/p = ⌈W/p⌉ for p ≥ 1. p = 0 never occurs in sgFinset. Benign. |
| 23 | sumCeil | nat_truncating_sub | W + p − 1 ≥ W − 1 ≥ 0 exactly, since W ≥ 1. Never truncates. Benign. |
| 24 | sumFloor | division_operator, ℕ | Floor division is intended (lower fixed-point sum). Benign. |
| 25–27 | tail_landed / shift1 / stacked | division_operator, ℝ | Numerals over 10^10. Benign. |

All 27 entries are accounted for. The only footgun with semantic weight is #5 (`tsum`), and in every
theorem that uses S21 it is covered by the KlyveSieveSegmentsHyp hypothesis.

## 5. Flags and bounded arithmetic spot-checks

Spot-checks ran in the foreground with exact `Fraction`/`Decimal` arithmetic (script `checks.py` in this
folder, under a 600 s timeout; it took about a second):
- SC14 − SF14 = 132822315651 = 132822315652 − 1. This matches `fixed_point_enclosure`'s third conjunct
  with partial_sum's count.
- SF14/2^96 = 1.4929175838939786984992462…, which is ≥ the lower bound 1.4929175838939786984992 (margin
  4.6·10^-23). SC14/2^96 = 1.4929175838939787001756995…, which is ≤ the upper bound
  1.4929175838939787001757 (margin 4.2·10^-25). Under CertifiedSieveSums14Hyp, the partial_sum bounds
  follow from `fixed_point_enclosure` at N = 10^14. Width (SC14−SF14)/2^96 = 1.6765·10^-18.
- Partial-sum upper bound plus tail, compared with the enclosure upper bound (all strict, margins about
  7·10^-8 to 1·10^-7):
  landed 1.78482002709… < 1.7848201; shift1 1.77846742869… < 1.7784675; stacked 1.77673020159… < 1.7767303.
  Lower: 1.4929175 < 1.49291758389…, and terms ≥ 0 give S21 ≥ sgSumR(10^14) once summable.
  The arithmetic is internally consistent.
- 99999999999821 and 199999999999643 are prime, and no n ∈ (99999999999821, 10^14] has n and 2n+1 both
  prime. This used deterministic Miller–Rabin (bases ≤ 41, valid below 3.3·10^24) over all 179 n.
- Sign and size of ptF at y = e^L for each row L (real exponent 0.2): 0.752, 2.399, 3.689, 4.700, 5.495,
  6.121, 7.006, 7.757, 8.038, 8.413, 8.465, 8.525, 8.588, 8.627, 8.645, 8.662, 8.671, 8.679, 8.688, 8.697,
  8.706, 8.714. It is positive from log y = 24 onward and tends to 8.72606 > 8.45001 (the last B).
  Scanning log y ∈ [24, 1000) in steps of 0.01 (floating point, heuristic only), ptF(y) is below the best
  applicable row B only for log y ∈ [24, ≈24.12) (ptF < 0.97) and above it afterwards. If the exponent
  were ℕ 0, ptF would be 0 throughout that range, and PlattTrudgianHypH would be implied by row (24, 0.97).

**Flags**
1. **Exponent type of `x ^ (1 / 5)` in ptF is inferred, not displayed.** The reading as real 1/5 rests on
   the footgun detector's "at Real only" evidence. A reviewer with the elaborated term should confirm
   `HPow ℝ ℝ ℝ` (Real.rpow) rather than `Monoid.npow` with the ℕ exponent 0.
2. **No statement about S21 is unconditional.** All six S21 theorems and `summable_sgTerm` depend on
   external hypotheses. `CertifiedSieveSums14Hyp` is a finite closed claim whose truth is not checkable
   here (10^14 range). It is internally consistent with the theorems (above). `KlyveSieveSegmentsHyp`
   and `PlattTrudgianHypH` are infinite, uniform-in-M interval bounds. If any of them is false, the
   theorems assuming it are vacuous. The packet contains nothing that decides them.
3. **`tail_*` alone is satisfiable by the junk value S21 = 0** (0 − 1.49… ≤ 0.29). Read in isolation, it
   carries content only together with `summable_sgTerm` under the same KlyveSieveSegmentsHyp.
4. **Redundancy:** `enclosure_shift1` ⇒ `enclosure_landed` and `tail_shift1` ⇒ `tail_landed` (same
   hypotheses, tighter constants). Within each enclosure, the 4-decimal pair is implied by the 7-decimal
   pair.
5. **`partial_sum_10_14` bundles closed decidable facts** (primality of 99999999999821 and 2·it+1, no
   Sophie Germain n above it up to 10^14) under the CertifiedSieveSums14Hyp hypothesis that they do not
   need.
6. **`fixed_point_enclosure`'s `2 ≤ N` guard is not needed for truth.** For N ≤ 1, sgFinset N = ∅, so
   every side is 0 (0 ≤ 0 ≤ 0, and the ℕ identity 0 = 0 − 1 = 0 holds via truncation). The guard only
   ensures the ℕ subtraction `sgCount N − 1` does not truncate.
7. PlattTrudgianHypH is weaker than Klyve row (24, 0.97) on the narrow band log y ∈ [24, ≈24.12), per the
   heuristic scan. The stacked results assume both, so this only shows that each hypothesis supplies the
   better bound on a different range of y.
