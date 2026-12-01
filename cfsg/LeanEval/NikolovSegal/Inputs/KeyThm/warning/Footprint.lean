module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Footprint bound for reduced polynomials over a finite field -/

public section

namespace NikolovSegal.KeyThm.Warning

open MvPolynomial

/-- Footprint bound (Alon–Füredi) for polynomials with all exponents `< q`. -/
theorem footprint {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P ≠ 0 →
      (∀ m ∈ P.support, ∀ i, m i < Fintype.card K) →
      ∃ m ∈ P.support, ∏ i, (Fintype.card K - m i) ≤
        Fintype.card {x : Fin n → K // eval x P ≠ 0} := by
  intro n
  induction n with
  | zero =>
    intro P hP _
    refine ⟨0, ?_, ?_⟩
    · have : P = C (P.coeff 0) := by
        ext m; have : m = 0 := Subsingleton.elim _ _
        subst this; simp
      rw [mem_support_iff]
      intro h; apply hP; rw [this, h]; simp
    · have h0 : eval (Fin.elim0 : Fin 0 → K) P ≠ 0 := by
        have : P = C (P.coeff 0) := by
          ext m; have : m = 0 := Subsingleton.elim _ _
          subst this; simp
        rw [this]; simp only [eval_C]
        intro h; apply hP; rw [this, h]; simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Fintype.card_pos_iff.2 ⟨⟨Fin.elim0, h0⟩⟩
  | succ n ih =>
    intro P hP hsupp
    set q := Fintype.card K with hq
    set p := finSuccEquiv K n P with hp
    have hp0 : p ≠ 0 := by simpa [hp] using hP
    set j := p.natDegree with hj
    set g := p.leadingCoeff with hg
    have hg0 : g ≠ 0 := by simpa [hg] using hp0
    have hgc : ∀ m, g.coeff m = P.coeff (Finsupp.cons j m) := by
      intro m; rw [hg, Polynomial.leadingCoeff, ← hj, hp, finSuccEquiv_coeff_coeff]
    have hgsupp : ∀ m ∈ g.support, ∀ i, m i < q := by
      intro m hm i
      rw [mem_support_iff, hgc] at hm
      have := hsupp _ (mem_support_iff.2 hm) i.succ
      simpa using this
    have hjq : j < q := by
      obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hg0
      rw [hgc] at hm
      have := hsupp _ (mem_support_iff.2 hm) 0
      simpa using this
    obtain ⟨m0, hm0, hbound⟩ := ih g hg0 hgsupp
    refine ⟨Finsupp.cons j m0, ?_, ?_⟩
    · rw [mem_support_iff, ← hgc]; exact mem_support_iff.1 hm0
    · rw [Fin.prod_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      -- count
      let T : Finset (Fin n → K) := Finset.univ.filter fun s => eval s g ≠ 0
      have hT : T.card = Fintype.card {s : Fin n → K // eval s g ≠ 0} := by
        rw [Fintype.card_subtype]
      have key : ∀ s ∈ T, q - j ≤ (Finset.univ.filter fun y : K =>
          eval (Fin.cons y s : Fin (n+1) → K) P ≠ 0).card := by
        intro s hs
        have hs' : eval s g ≠ 0 := (Finset.mem_filter.1 hs).2
        set r := p.map (eval s) with hr
        have hcj : r.coeff j = eval s g := by
          rw [hr, Polynomial.coeff_map]; rfl
        have hr0 : r ≠ 0 := by
          intro h; apply hs'; rw [← hcj, h]; simp
        have hdeg : r.natDegree = j := by
          apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          · exact (Polynomial.natDegree_map_le).trans le_rfl
          · rw [hcj]; exact hs'
        have hroots : (r.roots.toFinset).card ≤ j := by
          calc _ ≤ r.roots.card := Multiset.toFinset_card_le _
            _ ≤ r.natDegree := Polynomial.card_roots' r
            _ = j := hdeg
        have : (Finset.univ.filter fun y : K => ¬ (eval (Fin.cons y s : Fin (n+1) → K) P ≠ 0)) ⊆
            r.roots.toFinset := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
          rw [eval_eq_eval_mv_eval'] at hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0, Polynomial.IsRoot, hr]
          exact hy
        have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
          (fun y : K => eval (Fin.cons y s : Fin (n+1) → K) P ≠ 0)
        have h3 := Finset.card_le_card this
        simp only [Finset.card_univ] at h2
        omega
      have hcard : Fintype.card {x : Fin (n+1) → K // eval x P ≠ 0} =
          ∑ s : Fin n → K, (Finset.univ.filter fun y : K =>
            eval (Fin.cons y s : Fin (n+1) → K) P ≠ 0).card := by
        rw [Fintype.card_subtype, Finset.card_filter]
        simp only [Finset.card_filter]
        rw [← Fintype.sum_prod_type_right (f := fun (p : K × (Fin n → K)) =>
          if eval (Fin.cons p.1 p.2 : Fin (n+1) → K) P ≠ 0 then 1 else 0)]
        symm
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ => K)) _ _ ?_
        intro x
        simp [Fin.consEquiv]
        by_cases h : (eval (Fin.cons x.1 x.2 : Fin (n+1) → K)) P = 0 <;> simp [h]
      have hsum : ∑ s ∈ T, (q - j) ≤ ∑ s : Fin n → K, (Finset.univ.filter fun y : K =>
            eval (Fin.cons y s : Fin (n+1) → K) P ≠ 0).card :=
        (Finset.sum_le_sum key).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
      rw [hcard]
      simp only [Finset.sum_const, smul_eq_mul] at hsum
      calc (q - j) * ∏ i, (q - m0 i) ≤ (q - j) * Fintype.card {s : Fin n → K // eval s g ≠ 0} :=
            Nat.mul_le_mul_left _ hbound
        _ = T.card * (q - j) := by rw [hT, mul_comm]
        _ ≤ _ := hsum

end NikolovSegal.KeyThm.Warning
