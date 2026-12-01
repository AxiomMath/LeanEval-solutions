module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.MaxIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.Residue

set_option maxSynthPendingDepth 3

/-!
# Final algebraic step of leaf 1
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Split.L1

theorem exists_maximal_homs_of_data {k A B C Ξ : Type u} [Field k] [Infinite k] [CommRing A]
    [IsDomain A] [Algebra k A] [CommRing B] [Algebra A B] [CommRing C] [IsDomain C] [Algebra A C]
    [FaithfulSMul A C] [Algebra k C] [IsScalarTower k A C] [Algebra.FiniteType k C]
    [Fintype Ξ] [DecidableEq Ξ] (ι : Ξ → (B →ₐ[A] C)) (θ : B)
    (hθ : ∀ σ τ, σ ≠ τ → ∃ a : A, a ≠ 0 ∧ algebraMap A C a ∈ Ideal.span {ι σ θ - ι τ θ})
    (ϑ : C) (hϑ : Transcendental k ϑ) (d : A) (hd0 : d ≠ 0)
    (hd : ∀ x : C, ∃ y ∈ Algebra.adjoin A {ϑ}, algebraMap A C d * x = y)
    (hfin : ∀ m : Ideal A, m.IsMaximal → Finite (B →ₐ[A] (A ⧸ m)))
    (f : A) (hf : f ≠ 0) :
    ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ Nat.card Ξ ≤ Nat.card (B →ₐ[A] (A ⧸ m)) := by
  classical
  have hex : ∀ p : Ξ × Ξ, ∃ a : A, a ≠ 0 ∧
      (p.1 ≠ p.2 → algebraMap A C a ∈ Ideal.span {ι p.1 θ - ι p.2 θ}) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_ne_zero, fun h => absurd hp h⟩
    · obtain ⟨a, ha0, haC⟩ := hθ p.1 p.2 hp
      exact ⟨a, ha0, fun _ => haC⟩
  choose a ha0 haC using hex
  let h : A := f * d * ∏ p ∈ Finset.univ.filter (fun p : Ξ × Ξ => p.1 ≠ p.2), a p
  have hh0 : h ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hd0) (Finset.prod_ne_zero_iff.2 fun p _ => ha0 p)
  have hg0 : algebraMap A C h ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A C)]
    exact hh0
  obtain ⟨n, hn, hgn, c, hcn⟩ := exists_maximal_avoiding (k := k) ϑ hϑ (algebraMap A C h) hg0
  -- divisors of `h` are not in `n`
  have hdvd : ∀ x : A, x ∣ h → algebraMap A C x ∉ n := by
    intro x ⟨y, hy⟩ hx
    apply hgn
    rw [hy, map_mul]
    exact n.mul_mem_right _ hx
  have hfn : algebraMap A C f ∉ n := hdvd f ⟨d * ∏ p ∈ Finset.univ.filter (fun p : Ξ × Ξ => p.1 ≠ p.2), a p, by
    simp [h, mul_assoc]⟩
  have hdn : algebraMap A C d ∉ n := hdvd d ⟨f * ∏ p ∈ Finset.univ.filter (fun p : Ξ × Ξ => p.1 ≠ p.2), a p, by
    simp [h]; ring⟩
  have han : ∀ p : Ξ × Ξ, p.1 ≠ p.2 → algebraMap A C (a p) ∉ n := by
    intro p hp
    refine hdvd (a p) ⟨f * d * ∏ q ∈ (Finset.univ.filter (fun p : Ξ × Ξ => p.1 ≠ p.2)).erase p, a q, ?_⟩
    simp only [h]
    rw [mul_assoc, ← Finset.mul_prod_erase _ _ (by simpa using hp : p ∈ Finset.univ.filter (fun p : Ξ × Ξ => p.1 ≠ p.2))]
    ring
  haveI := hn
  haveI : (n.comap (algebraMap A C)).IsMaximal :=
    comap_isMaximal_of_finiteType (IsScalarTower.toAlgHom k A C) n
  set m : Ideal A := n.comap (algebraMap A C) with hm
  haveI hmmax : m.IsMaximal := inferInstance
  have hϑn : ϑ - algebraMap A C (algebraMap k A c) ∈ n := by
    rw [← IsScalarTower.algebraMap_apply]; exact hcn
  have hsurj := surj_residue ϑ d hd n (algebraMap k A c) hϑn hdn
  let q : A ⧸ m →ₐ[A] C ⧸ n := Ideal.quotientMapₐ n (Algebra.ofId A C) le_rfl
  have hqinj : Function.Injective q := by
    letI := Ideal.Quotient.field m
    exact (q.toRingHom).injective
  have hqsurj : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk m x, rfl⟩
  let e : (A ⧸ m) ≃ₐ[A] (C ⧸ n) := AlgEquiv.ofBijective q ⟨hqinj, hqsurj⟩
  let φ : Ξ → (B →ₐ[A] (A ⧸ m)) := fun σ =>
    (e.symm : (C ⧸ n) →ₐ[A] (A ⧸ m)).comp ((Ideal.Quotient.mkₐ A n).comp (ι σ))
  have hφ : Function.Injective φ := by
    intro σ τ hστ
    by_contra hne
    have h1 : Ideal.Quotient.mkₐ A n (ι σ θ) = Ideal.Quotient.mkₐ A n (ι τ θ) := by
      have := congrArg (fun g => g θ) hστ
      exact e.symm.injective this
    have h2 : ι σ θ - ι τ θ ∈ n := by
      rw [← Ideal.Quotient.eq]; exact h1
    exact han (σ, τ) hne (by
      have := (Ideal.span_singleton_le_iff_mem n).2 h2
      exact this (haC (σ, τ) hne))
  haveI := hfin m hmmax
  refine ⟨m, hmmax, ?_, Nat.card_le_card_of_injective φ hφ⟩
  intro hfm
  exact hfn hfm


end KLOS.Split.L1

end
