import Mathlib

/-!
# An F₂[t] analogue of Erdős #679 (structural lemma)

ω(f) = number of distinct monic irreducible factors of f.

**Lemma.** For every nonzero M and every n with deg M < deg n there is a
nonzero h with deg h = deg M such that M ∣ n + h. Hence ω(n + h) ≥ ω(M).

Taking M = product of as many distinct small irreducibles as fit in degree m
(ω(M) = ω_max(m) ≥ m / log₂ m + c·m / (log₂ m)²) gives, for every n of degree > m,
a shift h of degree exactly m with ω(n + h) ≥ ω_max(m): the F₂ analogue of the
disproof of the strong form of #679.
-/

open Polynomial

namespace F2Omega

abbrev P := Polynomial (ZMod 2)

noncomputable def omega (f : P) : ℕ∞ :=
  Set.encard {g : P | g.Monic ∧ Irreducible g ∧ g ∣ f}

lemma omega_mono {a b : P} (hab : a ∣ b) : omega a ≤ omega b :=
  Set.encard_le_encard fun _ hg => ⟨hg.1, hg.2.1, hg.2.2.trans hab⟩

lemma add_self (a : P) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem exists_shift (n M : P) (hM : M ≠ 0) (hlt : M.natDegree < n.natDegree) :
    ∃ h : P, h ≠ 0 ∧ h.natDegree = M.natDegree ∧ M ∣ n + h ∧
      (n + h).natDegree = n.natDegree := by
  have hr : (n % M).degree < M.degree := EuclideanDomain.mod_lt n hM
  have hdeg : (n % M + M).degree = M.degree := degree_add_eq_right_of_degree_lt hr
  refine ⟨n % M + M, ?_, natDegree_add_eq_right_of_degree_lt hr, ?_, ?_⟩
  · intro h0
    rw [h0, degree_zero] at hdeg
    exact hM (degree_eq_bot.mp hdeg.symm)
  · refine ⟨n / M + 1, ?_⟩
    have hdm := EuclideanDomain.div_add_mod n M
    calc n + (n % M + M) = (M * (n / M) + n % M) + (n % M + M) := by rw [hdm]
      _ = M * (n / M + 1) + (n % M + n % M) := by ring
      _ = M * (n / M + 1) := by rw [add_self, add_zero]
  · apply natDegree_add_eq_left_of_degree_lt
    rw [hdeg]
    exact degree_lt_degree hlt

/-- The F₂[t] analogue of the #679 lower bound: every n of degree > deg M has a
shift of degree exactly deg M whose number of distinct irreducible factors is at
least ω(M). -/
theorem omega_shift (n M : P) (hM : M ≠ 0) (hlt : M.natDegree < n.natDegree) :
    ∃ h : P, h ≠ 0 ∧ h.natDegree = M.natDegree ∧ omega M ≤ omega (n + h) ∧
      (n + h).natDegree = n.natDegree := by
  obtain ⟨h, h0, hd, hdvd, hn⟩ := exists_shift n M hM hlt
  exact ⟨h, h0, hd, omega_mono hdvd, hn⟩

end F2Omega
