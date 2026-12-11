# A polynomial analogue of Erdős Problem #647 over F₂[t]

[Erdős Problem #647](https://www.erdosproblems.com/647) (Erdős–Selfridge) asks whether some n > 24 satisfies
max_{m<n} (m + τ(m)) ≤ n + 2, i.e. τ(n − k) ≤ k + 2 for all 1 ≤ k < n.

## The analogue

For monic n ∈ F_q[t] of degree D, call n **safe** if

    τ(n + h) ≤ q^deg(h) + 2   for every nonzero h with deg h < D,

where τ counts monic divisors.

## Theorem (q = 2)

No polynomial over F₂ of degree ≥ 4 is safe. The safe ones of degree ≤ 3 are
t, t+1; t², t²+1, t²+t; t³+t, t³+t².

**Proof.** h = 1 gives τ(n+1) ≤ 3. If L ∈ {t, t+1} divided n+1, then 1, L, (n+1)/L, n+1
would be 4 distinct monic divisors; so neither does, hence n(0) = n(1) = 0 and t(t+1) | n.
Then n + t² + t = t(t+1)q with deg q = D − 2 ≥ 3 has the 8 distinct monic divisors
1, t, t+1, t(t+1), q, tq, (t+1)q, t(t+1)q (when q = t(t+1), use 1, t, t+1, t², t(t+1), t²(t+1), t²(t+1)² instead), but the allowance at h = t² + t is 6. ∎

## Lean 4 formalization

`F2Barrier.lean` proves the full theorem (every degree ≥ 4) against Mathlib (`Polynomial (ZMod 2)`), with τ defined as
`Set.encard {g | g.Monic ∧ g ∣ f}`:

```lean
theorem not_safe (n : P) (hn : 4 ≤ n.natDegree) : ¬ Safe n
```

`#print axioms F2Barrier.not_safe` → `[propext, Classical.choice, Quot.sound]` (no `sorry`, no native computation).
To check it, place the file in any Lean 4 project depending on Mathlib and run `lake env lean F2Barrier.lean`.

## Computations

Exhaustive searches find no safe polynomials beyond small degree: F₂ (degrees 1–24), F₃ (1–13), F₄ (1–10), F₅ (1–8).
The F₂ argument does not transfer: over F_q, t^q − t has size q^q but forces only 2^(q+1) divisors, and over ℤ
2τ(k) ≤ k + 2 for every k, so no congruence argument alone can exclude n ≡ 0 (mod M). This is consistent with the
known reduction of #647 to prime-tuple conditions.

## AI assistance

The author is not a professional mathematician. This was worked out in a session with Claude (Anthropic), which
proposed the F_q[t] formulation, found the proof, wrote the search code and the Lean file. The theorem is
machine-checked, so it does not rely on trusting the author or the AI. Novelty was checked only by a brief
literature search; references to prior appearances are welcome.



---

# A second analogue: Erdős Problem #679 over F₂[t]

[Erdős Problem #679](https://www.erdosproblems.com/679) asks whether, for every ε > 0, infinitely many n satisfy
ω(n − k) < (1+ε) log k / log log k for all sufficiently large k < n (ω = number of distinct prime factors).
A stronger form (with + O(1) in place of the factor 1+ε) was disproved on the problem page (DottedCalculator):
every large n has some k with ω(n − k) ≥ log k / log log k + c log k / (log log k)².

**Analogue.** Over F₂[t], with h of degree m playing the role of k (so log k ↔ m, log log k ↔ log₂ m) and
ω(f) the number of distinct monic irreducible factors, ask for n with ω(n + h) < (1+ε) m / log₂ m for all
h with large degree m < deg n. Here m / log₂ m is the maximal order of ω over polynomials of degree m.

## Theorem (F₂ analogue of the disproof of the strong form)

Let ω_max(m) be the largest ω(M) over nonzero M of degree ≤ m (take M = product of the smallest irreducibles).
For every m and every n with deg n > m there is h with **deg h = m exactly** and ω(n + h) ≥ ω_max(m).
Since ω_max(m) = m / log₂ m + (2 + o(1)) m / (log₂ m)² (Gauss's count of irreducibles), every large n has shifts with
ω(n + h) ≥ deg h / log₂ deg h + c · deg h / (log₂ deg h)², so the + O(1) form fails over F₂ too.

**Proof.** Take M with ω(M) = ω_max(m), padded with extra factors of t so that deg M = m exactly
(this does not change ω). Set h = (n mod M) + M. Then deg h = deg M, and in characteristic 2, n + h = M·(n div M) + 2·(n mod M) + M = M·(n div M + 1),
so M ∣ n + h and ω(n + h) ≥ ω(M). (Over F₂ a "short interval" n + {h : deg h < m} is a complete residue system
mod any M of degree m, which is what makes this a three-line argument; over ℤ it took real work.) ∎

**Lean.** `F2Omega.lean` proves the structural part:

```lean
theorem omega_shift (n M : P) (hM : M ≠ 0) (hlt : M.natDegree < n.natDegree) :
    ∃ h : P, h ≠ 0 ∧ h.natDegree = M.natDegree ∧ omega M ≤ omega (n + h) ∧
      (n + h).natDegree = n.natDegree
```

`#print axioms F2Omega.omega_shift` → `[propext, Classical.choice, Quot.sound]`. The asymptotic for ω_max is the
classical irreducible count and is not formalized; it was also checked numerically for m up to 4·10⁶
(excess over m/log₂ m between 2.3 and 3.0 times m/(log₂ m)², and ≥ 4.7 for all 64 ≤ m < 65536).

## Computations on the main (1+ε) question

For every n of degree d ≤ 24 (all ~3.4·10⁷ polynomials) we computed
f(n) = max over J ≤ m < d of max_{deg h = m} ω(n+h) / (m / log₂ m).

| cutoff J | min f(n) at d = 18 | min f(n) at d = 24 |
|---|---|---|
| 4  | 2.15 | 2.41 |
| 8  | 1.99 | 2.25 |
| 12 | 1.79 | 1.99 |

No n of any degree has f(n) < 1.5, and the minimum grows with d. This suggests the F₂ answer to the main question
is **negative**, matching Lau's conjecture for the integers. A proof seems to need factorization statistics in very
short intervals of F₂[t] (the forced part above gives exactly the main term with no 1+ε to spare), which is beyond
current methods.

The same AI-assistance note as above applies.
