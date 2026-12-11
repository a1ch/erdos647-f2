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


