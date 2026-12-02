# Claims for `sophie-germain-primes-sieve`

Informal statements for statement-fidelity auditing of `SophieGermainBrun` (`Challenge.lean`, 9 compared theorems in namespace `SophieGermainBrunChallenge`), extracted from the companion Draft 1 manuscript (`sources/hughes-sophie-germain-primes-sieve-draft1.tex`, kept unchanged beside this file) together with the mathematical soundness correction to the Platt–Trudgian constant $A_8$ in Hypothesis H.

## Notation

* A prime $p$ is a *Sophie Germain prime* (`IsSophieGermain p`) if $2p + 1$ is also prime.
* For $N \in \mathbb{N}$, $\pi_{2,1}(N)$ (`sgCount N`) is the number of Sophie Germain primes $p \le N$, and $S(N) = \sum_{p \le N,\, 2p+1\text{ prime}} 1/p$ (`sgSumR N`) is their reciprocal partial sum.
* `sgTerm p` is $1/p$ if $p$ is a Sophie Germain prime and $0$ otherwise; $S_{2,1} = \sum_{p,\, 2p+1\text{ prime}} 1/p$ (`S21`) is the sum of the series (matching $\lim_{x \to \infty} S(x)$ whenever the series converges).
* Fix $x_0 = 10^{14}$ and scale $W = 2^{96}$. For a finite set $S$ of positive integers, $F_S = \sum_{p \in S} \lfloor W / p \rfloor$ (`sumFloor S`) and $C_S = \sum_{p \in S} \lceil W / p \rceil$ (`sumCeil S`). Write $F_N, C_N$ for $S = \{p \le N : p,\ 2p+1\text{ prime}\}$.
* Let $c_2 = \prod_{p > 2} p(p-2)/(p-1)^2 = 0.6601618158468695739278\ldots$ be the twin prime constant (OEIS A005597), and let $C = 2 c_2$ so $8C = 16 c_2$. The upper rational constant `cRV` is $16 \cdot 0.66016181584686957393 \ge 16 c_2$ ($c_2$ rounded upward at the 20th decimal place).
* Logarithms are natural.

## Atomic External Hypotheses

No custom `axiom` is declared. All non-unconditional compared theorems take explicit `Prop`-valued arguments from the following three atomic external inputs:

1. **`CertifiedSieveSums14Hyp` (`external_compute_scale`).**
   The exact $2^{96}$-scaled floor and ceiling accumulator sums over all Sophie Germain primes $p \le 10^{14}$ reported by the bulk sieve are
   $$F_{10^{14}} = 118281116957155007512238473743, \qquad C_{10^{14}} = 118281116957155007645060789394.$$
   Nothing derived (count, largest prime, decimal enclosure, or tail) is assumed; Lean derives $\pi_{2,1}(10^{14}) = 132{,}822{,}315{,}652$, the Pratt primality and maximality of $99{,}999{,}999{,}999{,}821$, and the 22-decimal enclosure of $S(10^{14})$ from these two natural-number equalities alone.

2. **`KlyveSieveSegmentsHyp` (`external_literature_not_in_mathlib`).**
   *Theorem RV* (H. Riesel and R. C. Vaughan, *On sums of primes*, Ark. Mat. 21 (1983), 45–74, Lemma 5, inequality (3.20), and the 22-row table on p. 54, for $(a, b) = (2, 1)$; restated by S. S. Wagstaff Jr., *Sum of reciprocals of Germain primes*, J. Integer Seq. 24 (2021), Art. 21.9.5, Theorem 2). Let $(L, B)$ be any of the 22 rows
   $$(24, 0.97),\ (25, 2.31),\ (26, 3.40),\ (27, 4.28),\ (28, 5.00),\ (29, 5.58),\ (31, 6.45),\ (34, 7.24),$$
   $$(36, 7.56),\ (42, 8.04),\ (44, 8.11),\ (48, 8.2054),\ (60, 8.302),\ (82, 8.3503),\ (100, 8.3708),$$
   $$(127, 8.3905),\ (147, 8.4004),\ (174, 8.4102),\ (214, 8.4201),\ (278, 8.4301),\ (396, 8.44004),\ (690, 8.45001).$$
   For every $M, y \in \mathbb{N}$ with $\log y \ge L$, the number of Sophie Germain primes in $(M, M + y]$ satisfies
   $$\pi_{2,1}(M + y) - \pi_{2,1}(M) \le \frac{\text{\texttt{cRV}}\cdot y}{\log y\,(B + \log y)} + 2\sqrt{y}.$$

3. **`PlattTrudgianHypH` (`external_literature_not_in_mathlib`, conditional — used only in `tail_stacked` and `enclosure_stacked`).**
   *Hypothesis H* (modelled on D. J. Platt and T. S. Trudgian, *Improved bounds on Brun's constant*, Springer Proc. Math. Stat. 313 (2020), 395–406, arXiv:1803.01925, Lemmas 1, 2, 4 and Section 4.2, with $\alpha = 2/5$, transported from twin primes $(p, p+2)$ on $[1, x]$ to Sophie Germain primes $(p, 2p+1)$ on intervals $(M, M + y]$ of length $y \ge e^{24}$). Define
   $$F(x) = \max\left\{0,\; A_6 + \frac{A_7}{\log x} - \frac{A_8}{x^{1/5}\log x} - \frac{A_9}{\sqrt{x}\,\log x}\right\}$$
   with outward-rounded constants (each rounded in the direction that lowers $F$ and thus weakens the hypothesis):
   $$A_6 = 8.72606,\qquad A_7 = -8.13199,\qquad A_8 = 22267.55,\qquad A_9 = 27.6336.$$
   *Note on $A_8$ (soundness correction relative to Draft 1).* Platt and Trudgian (§4.2) printed $A_8 < 22267.54$ alongside $A_9 < 27.63359$, but their own Lemmas 1 and 4 evaluate $A_8 = 16 C\, c(2/5)\, H(-2/5)\, \rho^{1/5} = 22267.54128\ldots < 22267.5413$, slightly above $22267.54$ (just as their formula for $A_9$ evaluates slightly above $27.63359$, for which Draft 1 already rounded outward to $A_9 = 27.6336$). Rounding $A_8$ outward to $22267.55 \ge 22267.5413$ strictly lowers $F(x)$ and weakens Hypothesis H relative to Draft 1's $A_8 = 22267.54$, so every bound proved from this corrected Hypothesis H is strictly stronger and genuinely implied by Platt–Trudgian Lemmas 1 and 4. For every $M, y \in \mathbb{N}$ with $\log y \ge 24$, Hypothesis H states
   $$\pi_{2,1}(M + y) - \pi_{2,1}(M) \le \frac{\text{\texttt{cRV}}\cdot y}{\log y\,(F(y) + \log y)} + 2\sqrt{y}.$$

## Formalized Claims (9 Compared Theorems in `Challenge.lean`)

1. **`lem_fixed` (`SophieGermainBrunChallenge.fixed_point_enclosure`, Lemma 1, unconditional).**
   Let $N$ be a natural number with $N \ge 2$, let $W = 2^{96}$, and let $F_N$ and $C_N$ be the sums of $\lfloor W/p \rfloor$ and of $\lceil W/p \rceil$ over the Sophie Germain primes $p \le N$. Then $F_N / W \le S(N) \le C_N / W$ and $C_N - F_N = \pi_{2,1}(N) - 1$.

2. **`prop_partial` (`SophieGermainBrunChallenge.partial_sum_10_14`, Proposition 1, main — given `CertifiedSieveSums14Hyp`).**
   There are exactly $132{,}822{,}315{,}652$ Sophie Germain primes $p \le 10^{14}$, the largest of them is $99{,}999{,}999{,}999{,}821$, and
   $$1.4929175838939786984992 \le S(10^{14}) \le 1.4929175838939787001757.$$

3. **`lem_abel_convergence` (`SophieGermainBrunChallenge.summable_sgTerm`, Lemma 3 convergence — given `KlyveSieveSegmentsHyp`).**
   The series $\sum 1/p$ over the Sophie Germain primes converges.

4. **`tail_landed` (`SophieGermainBrunChallenge.tail_landed`, Section 4 bound (a) tail, main — given `CertifiedSieveSums14Hyp` and `KlyveSieveSegmentsHyp`).**
   From $x_0 = 10^{14}$, the bound (a) alone gives the tail bound $S_{2,1} - S(10^{14}) \le 0.2919024432$.

5. **`lem_tail_unconditional` (`SophieGermainBrunChallenge.tail_shift1`, Lemma 4 unconditional tail, main — given `CertifiedSieveSums14Hyp` and `KlyveSieveSegmentsHyp`).**
   $S_{2,1} - S(10^{14}) \le 0.2855498448$.

6. **`lem_tail_under_H` (`SophieGermainBrunChallenge.tail_stacked`, Lemma 4 conditional tail, main — given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`, and `PlattTrudgianHypH`).**
   If Hypothesis H holds (with the outward-rounded constants above, including $A_8 = 22267.55$), then $S_{2,1} - S(10^{14}) \le 0.2838126177$.

7. **`enclosure_landed` (`SophieGermainBrunChallenge.enclosure_landed`, Section 4 bound (a) enclosure, main — given `CertifiedSieveSums14Hyp` and `KlyveSieveSegmentsHyp`).**
   $1.4929175 < S_{2,1} < 1.7848201$, and in particular $1.4929 < S_{2,1} < 1.7849$.

8. **`thm_main` (`SophieGermainBrunChallenge.enclosure_shift1`, Theorem 1, main — given `CertifiedSieveSums14Hyp` and `KlyveSieveSegmentsHyp`).**
   $1.4929175 < S_{2,1} < 1.7784675$. In particular $1.4929 < S_{2,1} < 1.7785$.

9. **`prop_cond` (`SophieGermainBrunChallenge.enclosure_stacked`, Proposition 2, main — given `CertifiedSieveSums14Hyp`, `KlyveSieveSegmentsHyp`, and `PlattTrudgianHypH`).**
   If Hypothesis H holds (with $A_8 = 22267.55$), then $1.4929175 < S_{2,1} < 1.7767303$, and so $1.4929 < S_{2,1} < 1.7768$.
