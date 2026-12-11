import Mathlib

/-!
# Polynomial analogue of Erdős #647 over F₂

For n ∈ F₂[t] call n *safe* if every nonzero h with deg h < deg n has
τ(n + h) ≤ 2^(deg h) + 2, where τ counts monic divisors.

**Theorem.** No n of degree ≥ 4 is safe.

Proof: h = 1 forces τ(n+1) ≤ 3, which rules out t ∣ n+1 and (t+1) ∣ n+1, so t(t+1) ∣ n.
Then n + t² + t = t(t+1)q has the 8 distinct monic divisors
1, t, t+1, t(t+1), q, tq, (t+1)q, t(t+1)q, but h = t² + t allows only 6.
-/

open Polynomial

namespace F2Barrier

abbrev P := Polynomial (ZMod 2)

noncomputable def tau (f : P) : ℕ∞ := Set.encard {g : P | g.Monic ∧ g ∣ f}

def Safe (n : P) : Prop :=
  ∀ h : P, h ≠ 0 → h.natDegree < n.natDegree → tau (n + h) ≤ ((2 ^ h.natDegree + 2 : ℕ) : ℕ∞)

lemma monic_of_ne_zero {p : P} (hp : p ≠ 0) : p.Monic := by
  have h := leadingCoeff_ne_zero.mpr hp
  unfold Monic
  generalize p.leadingCoeff = c at h ⊢
  revert c; decide

lemma zmod2_eq_zero_of_add_one_ne_zero : ∀ x : ZMod 2, x + 1 ≠ 0 → x = 0 := by decide

lemma natDegree_X_add_one : (X + 1 : P).natDegree = 1 := by
  simpa using (natDegree_X_add_C (1 : ZMod 2) : (X + C 1 : P).natDegree = 1)

lemma X_add_one_ne_zero : (X + 1 : P) ≠ 0 := by
  intro h; have := natDegree_X_add_one; rw [h] at this; simp at this

lemma X_ne_X_add_one : (X : P) ≠ X + 1 := by
  intro h; have := congrArg (fun p : P => p.coeff 0) h; simp at this

lemma X_add_one_eq : (X + 1 : P) = X - C 1 := by
  rw [sub_eq_add_neg, ← C_neg, show (-1 : ZMod 2) = 1 by decide, C_1]

/-- a list of distinct monic divisors bounds τ from below -/
lemma tau_ge_of_list {f : P} (l : List P) (hnd : l.Nodup)
    (hdiv : ∀ g ∈ l, g ≠ 0 ∧ g ∣ f) : ((l.length : ℕ) : ℕ∞) ≤ tau f := by
  let S : Finset P := ⟨(l : Multiset P), hnd⟩
  have hS : S.card = l.length := Multiset.coe_card l
  have hsub : (S : Set P) ⊆ {g : P | g.Monic ∧ g ∣ f} := by
    intro g hg
    have hgl : g ∈ l := Multiset.mem_coe.mp hg
    exact ⟨monic_of_ne_zero (hdiv g hgl).1, (hdiv g hgl).2⟩
  have := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hS] at this
  exact this

lemma ne_of_nd {p r : P} {a b : ℕ} (hp : p.natDegree = a) (hr : r.natDegree = b)
    (hab : a ≠ b) : p ≠ r := by
  intro h; rw [h] at hp; omega

/-- Step A: if τ(f) ≤ 3 and deg f ≥ 3 then the linear polynomial L ∤ f. -/
lemma not_dvd_of_tau_le_three {f L : P} (hL : L.natDegree = 1) (hf : 3 ≤ f.natDegree)
    (htau : tau f ≤ ((3 : ℕ) : ℕ∞)) : ¬ L ∣ f := by
  rintro ⟨r, hr⟩
  have hf0 : f ≠ 0 := by intro h; rw [h] at hf; simp at hf
  have hL0 : L ≠ 0 := by intro h; rw [h] at hL; simp at hL
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact hf0 hr
  have hdr : r.natDegree = f.natDegree - 1 := by
    have := natDegree_mul hL0 hr0; rw [← hr, hL] at this; omega
  have h1 : (1 : P).natDegree = 0 := natDegree_one
  have hnd : [1, L, r, f].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      List.nodup_nil, or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨ne_of_nd h1 hL (by omega), ne_of_nd h1 hdr (by omega), ne_of_nd h1 rfl (by omega)⟩,
      ⟨ne_of_nd hL hdr (by omega), ne_of_nd hL rfl (by omega)⟩, ne_of_nd hdr rfl (by omega)⟩
  have hdiv : ∀ g ∈ [1, L, r, f], g ≠ 0 ∧ g ∣ f := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨one_ne_zero, one_dvd _⟩
    · exact ⟨hL0, ⟨r, hr⟩⟩
    · exact ⟨hr0, ⟨g * 0 + L, by rw [hr]; ring⟩⟩
    · exact ⟨hf0, dvd_refl _⟩
  have := le_trans (tau_ge_of_list _ hnd hdiv) htau
  simp only [List.length_cons, List.length_nil] at this
  norm_cast at this

theorem not_safe (n : P) (hn : 4 ≤ n.natDegree) : ¬ Safe n := by
  intro hs
  set D := n.natDegree with hD
  have h1ne : (1 : P) ≠ 0 := one_ne_zero
  -- Step A: τ(n + 1) ≤ 3
  have hA := hs 1 h1ne (by simp; omega)
  simp only [natDegree_one, pow_zero] at hA
  have hdn1 : (n + 1).natDegree = D := by
    rw [natDegree_add_eq_left_of_natDegree_lt]; simp; omega
  have hX : ¬ (X : P) ∣ n + 1 :=
    not_dvd_of_tau_le_three natDegree_X (by omega) (by simpa using hA)
  have hX1 : ¬ (X + 1 : P) ∣ n + 1 :=
    not_dvd_of_tau_le_three natDegree_X_add_one (by omega) (by simpa using hA)
  -- so n(0) = n(1) = 0
  have hn0 : (X : P) ∣ n := by
    rw [X_dvd_iff]
    have : (n + 1).coeff 0 ≠ 0 := fun h => hX (X_dvd_iff.mpr h)
    rw [coeff_add, show (1 : P).coeff 0 = 1 from by simp] at this
    exact zmod2_eq_zero_of_add_one_ne_zero _ this
  have hn1 : (X + 1 : P) ∣ n := by
    rw [X_add_one_eq, dvd_iff_isRoot]
    have : ¬ (n + 1).IsRoot 1 := fun h => hX1 (by rw [X_add_one_eq]; exact dvd_iff_isRoot.mpr h)
    simp only [IsRoot, eval_add, eval_one] at this
    exact zmod2_eq_zero_of_add_one_ne_zero _ this
  have hcop : IsCoprime (X : P) (X + 1) := ⟨-1, 1, by ring⟩
  have hXX1n : (X * (X + 1) : P) ∣ n := hcop.mul_dvd hn0 hn1
  -- Step B: m = n + X(X+1) = X(X+1) q
  set m := n + X * (X + 1) with hm
  have hdXX1 : (X * (X + 1) : P).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero X_add_one_ne_zero, natDegree_X, natDegree_X_add_one]
  have hdm : m.natDegree = D := by
    rw [hm, natDegree_add_eq_left_of_natDegree_lt]; rw [hdXX1]; omega
  obtain ⟨q, hq⟩ : (X * (X + 1) : P) ∣ m := dvd_add hXX1n (dvd_refl _)
  have hm0 : m ≠ 0 := by intro h; rw [h] at hdm; simp at hdm; omega
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hm0 hq
  have hXX10 : (X * (X + 1) : P) ≠ 0 := mul_ne_zero X_ne_zero X_add_one_ne_zero
  have hdq : q.natDegree = D - 2 := by
    have := natDegree_mul hXX10 hq0; rw [← hq, hdXX1, hdm] at this; omega
  have hdXq : (X * q).natDegree = D - 1 := by
    rw [natDegree_mul X_ne_zero hq0, natDegree_X, hdq]; omega
  have hdX1q : ((X + 1) * q).natDegree = D - 1 := by
    rw [natDegree_mul X_add_one_ne_zero hq0, natDegree_X_add_one, hdq]; omega
  have hXqne : (X * q : P) ≠ (X + 1) * q := by
    intro h
    have h' : (X + 1) * q - X * q = q := by ring
    rw [← h, sub_self] at h'
    exact hq0 h'.symm
  have hd1 : (1 : P).natDegree = 0 := natDegree_one
  have hdX : (X : P).natDegree = 1 := natDegree_X
  have hdX1 := natDegree_X_add_one
  have hB := hs (X * (X + 1)) hXX10 (by rw [hdXX1]; omega)
  rw [hdXX1] at hB
  by_cases hqX : q = X * (X + 1)
  · -- degree 4 special case: m = X²(X+1)², use 7 distinct divisors
    have hX2 : (X ^ 2 : P).natDegree = 2 := natDegree_X_pow 2
    have hX20 : (X ^ 2 : P) ≠ 0 := pow_ne_zero 2 X_ne_zero
    have hX2X1 : (X ^ 2 * (X + 1) : P).natDegree = 3 := by
      rw [natDegree_mul hX20 X_add_one_ne_zero, hX2, natDegree_X_add_one]
    have hdm4 : D = 4 := by rw [hqX, hdXX1] at hdq; omega
    have hne : (X ^ 2 : P) ≠ X * (X + 1) := by
      intro h
      have h1 := congrArg (eval (1 : ZMod 2)) h
      simp only [eval_pow, eval_X, eval_mul, eval_add, eval_one] at h1
      revert h1; decide
    have hnd : [1, X, X + 1, X ^ 2, X * (X + 1), X ^ 2 * (X + 1), m].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, or_false, not_or, not_false_eq_true, and_true]
      refine ⟨⟨ne_of_nd hd1 hdX (by omega), ne_of_nd hd1 hdX1 (by omega),
          ne_of_nd hd1 hX2 (by omega), ne_of_nd hd1 hdXX1 (by omega),
          ne_of_nd hd1 hX2X1 (by omega), ne_of_nd hd1 hdm (by omega)⟩,
        ⟨X_ne_X_add_one, ne_of_nd hdX hX2 (by omega), ne_of_nd hdX hdXX1 (by omega),
          ne_of_nd hdX hX2X1 (by omega), ne_of_nd hdX hdm (by omega)⟩,
        ⟨ne_of_nd hdX1 hX2 (by omega), ne_of_nd hdX1 hdXX1 (by omega),
          ne_of_nd hdX1 hX2X1 (by omega), ne_of_nd hdX1 hdm (by omega)⟩,
        ⟨hne, ne_of_nd hX2 hX2X1 (by omega), ne_of_nd hX2 hdm (by omega)⟩,
        ⟨ne_of_nd hdXX1 hX2X1 (by omega), ne_of_nd hdXX1 hdm (by omega)⟩,
        ne_of_nd hX2X1 hdm (by omega)⟩
    have hdiv : ∀ g ∈ [1, X, X + 1, X ^ 2, X * (X + 1), X ^ 2 * (X + 1), m],
        g ≠ 0 ∧ g ∣ m := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨one_ne_zero, one_dvd _⟩
      · exact ⟨X_ne_zero, ⟨(X + 1) * q, by rw [hq]; ring⟩⟩
      · exact ⟨X_add_one_ne_zero, ⟨X * q, by rw [hq]; ring⟩⟩
      · exact ⟨hX20, ⟨(X + 1) ^ 2, by rw [hq, hqX]; ring⟩⟩
      · exact ⟨hXX10, ⟨q, hq⟩⟩
      · exact ⟨mul_ne_zero hX20 X_add_one_ne_zero, ⟨X + 1, by rw [hq, hqX]; ring⟩⟩
      · exact ⟨hm0, dvd_refl _⟩
    have := le_trans (tau_ge_of_list _ hnd hdiv) hB
    simp only [List.length_cons, List.length_nil] at this
    norm_cast at this
  -- general case: 8 distinct monic divisors of m
  have hnd : [1, X, X + 1, X * (X + 1), q, X * q, (X + 1) * q, m].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨ne_of_nd hd1 hdX (by omega), ne_of_nd hd1 hdX1 (by omega),
        ne_of_nd hd1 hdXX1 (by omega), ne_of_nd hd1 hdq (by omega), ne_of_nd hd1 hdXq (by omega),
        ne_of_nd hd1 hdX1q (by omega), ne_of_nd hd1 hdm (by omega)⟩,
      ⟨X_ne_X_add_one, ne_of_nd hdX hdXX1 (by omega), ne_of_nd hdX hdq (by omega),
        ne_of_nd hdX hdXq (by omega), ne_of_nd hdX hdX1q (by omega), ne_of_nd hdX hdm (by omega)⟩,
      ⟨ne_of_nd hdX1 hdXX1 (by omega), ne_of_nd hdX1 hdq (by omega), ne_of_nd hdX1 hdXq (by omega),
        ne_of_nd hdX1 hdX1q (by omega), ne_of_nd hdX1 hdm (by omega)⟩,
      ⟨fun h => hqX h.symm, ne_of_nd hdXX1 hdXq (by omega),
        ne_of_nd hdXX1 hdX1q (by omega), ne_of_nd hdXX1 hdm (by omega)⟩,
      ⟨ne_of_nd hdq hdXq (by omega), ne_of_nd hdq hdX1q (by omega), ne_of_nd hdq hdm (by omega)⟩,
      ⟨hXqne, ne_of_nd hdXq hdm (by omega)⟩,
      ne_of_nd hdX1q hdm (by omega)⟩
  have hdiv : ∀ g ∈ [1, X, X + 1, X * (X + 1), q, X * q, (X + 1) * q, m],
      g ≠ 0 ∧ g ∣ m := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_ne_zero, one_dvd _⟩
    · exact ⟨X_ne_zero, ⟨(X + 1) * q, by rw [hq]; ring⟩⟩
    · exact ⟨X_add_one_ne_zero, ⟨X * q, by rw [hq]; ring⟩⟩
    · exact ⟨hXX10, ⟨q, hq⟩⟩
    · exact ⟨hq0, ⟨X * (X + 1), by rw [hq]; ring⟩⟩
    · exact ⟨mul_ne_zero X_ne_zero hq0, ⟨X + 1, by rw [hq]; ring⟩⟩
    · exact ⟨mul_ne_zero X_add_one_ne_zero hq0, ⟨X, by rw [hq]; ring⟩⟩
    · exact ⟨hm0, dvd_refl _⟩
  have := le_trans (tau_ge_of_list _ hnd hdiv) hB
  simp only [List.length_cons, List.length_nil] at this
  norm_cast at this
end F2Barrier

#print axioms F2Barrier.not_safe


