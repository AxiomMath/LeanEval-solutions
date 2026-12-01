module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbBCLam

set_option maxSynthPendingDepth 3

/-!
# Base change of graded pieces
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

/-- **Flat base change of graded pieces**: `(Ω[x]/𝔞Ω[x])_n` has the same `Ω`-dimension as
`(k[x]/𝔞)_n` has `k`-dimension (`𝔞 ∩ S_n ⊗ Ω = 𝔞Ω ∩ Ω_n`, linear algebra over a field). -/
theorem finrank_quotPiece_map {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (I : Ideal (Poly m k)) (n : ℕ) :
    Module.finrank Ω (quotPiece (Ideal.map (MvPolynomial.map (algebraMap k Ω)) I) n) =
      Module.finrank k (quotPiece I n) := by
  set J := Ideal.map (MvPolynomial.map (algebraMap k Ω)) I with hJ
  haveI : FiniteDimensional k (quotPiece I n) := by
    unfold quotPiece; infer_instance
  set r := Module.finrank k (quotPiece I n) with hr
  let b : Module.Basis (Fin r) k (quotPiece I n) := Module.finBasis k (quotPiece I n)
  have hbmem : ∀ i, ∃ v ∈ Vt m n k, Ideal.Quotient.mk I v = (b i : Poly m k ⧸ I) := by
    intro i
    obtain ⟨v, hv, h⟩ := (Submodule.mem_map.mp (b i).2)
    exact ⟨v, hv, h⟩
  choose v hvV hvb using hbmem
  let w : Fin r → Poly m Ω ⧸ J := fun i =>
    Ideal.Quotient.mkₐ Ω J (MvPolynomial.map (algebraMap k Ω) (v i))
  have hmapV : ∀ p ∈ Vt m n k, MvPolynomial.map (algebraMap k Ω) p ∈ Vt m n Ω := by
    intro p hp
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map _)
  -- C: the `w i` lie in the piece
  have hC : ∀ i, w i ∈ quotPiece J n := fun i =>
    Submodule.mem_map.mpr ⟨_, hmapV _ (hvV i), rfl⟩
  -- A1
  have hA1 : ∀ p ∈ Vt m n k, Ideal.Quotient.mkₐ Ω J (MvPolynomial.map (algebraMap k Ω) p) ∈
      Submodule.span Ω (Set.range w) := by
    intro p hp
    have hq : Ideal.Quotient.mk I p ∈ quotPiece I n := Submodule.mem_map.mpr ⟨p, hp, rfl⟩
    have hrepr := b.sum_repr ⟨_, hq⟩
    set c := b.repr ⟨_, hq⟩ with hc
    have h1 : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (∑ i, c i • v i) := by
      have := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hvb i]
      exact (_root_.map_smul (Ideal.Quotient.mkₐ k I) (c i) (v i)).symm
    have h2 : p - ∑ i, c i • v i ∈ I := Ideal.Quotient.eq.mp h1
    have h3 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k Ω)) h2
    rw [← hJ, map_sub, map_sum] at h3
    have h4 := (Ideal.Quotient.eq_zero_iff_mem.mpr h3)
    rw [map_sub, sub_eq_zero] at h4
    have hmap : ∀ (a : k) (q : Poly m k), MvPolynomial.map (algebraMap k Ω) (a • q) =
        algebraMap k Ω a • MvPolynomial.map (algebraMap k Ω) q := by
      intro a q
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.C_mul']
    have h5 : Ideal.Quotient.mkₐ Ω J (MvPolynomial.map (algebraMap k Ω) p) =
        ∑ i, algebraMap k Ω (c i) • w i := by
      have : Ideal.Quotient.mkₐ Ω J (MvPolynomial.map (algebraMap k Ω) p) =
          Ideal.Quotient.mkₐ Ω J (∑ i, MvPolynomial.map (algebraMap k Ω) (c i • v i)) := h4
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmap, _root_.map_smul]
    rw [h5]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- A
  have hA : quotPiece J n ≤ Submodule.span Ω (Set.range w) := by
    rintro z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    have hyh : y.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hy
    have hsum : Ideal.Quotient.mkₐ Ω J y = ∑ d ∈ y.support,
        y.coeff d • Ideal.Quotient.mkₐ Ω J
          (MvPolynomial.map (algebraMap k Ω) (MvPolynomial.monomial d (1 : k))) := by
      conv_lhs => rw [y.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.map_monomial, ← _root_.map_smul, map_one]
      congr 1
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    show Ideal.Quotient.mkₐ Ω J y ∈ _
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hA1 _ ?_)
    refine (MvPolynomial.mem_homogeneousSubmodule _ _).mpr ?_
    have := hyh (MvPolynomial.mem_support_iff.mp hd)
    exact MvPolynomial.isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact this)
  -- B
  have hB : LinearIndependent Ω w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : ∑ i, g i • MvPolynomial.map (algebraMap k Ω) (v i) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have : Ideal.Quotient.mkₐ Ω J (∑ i, g i • MvPolynomial.map (algebraMap k Ω) (v i)) = 0 := by
        rw [map_sum]
        simpa [w] using hg
      exact this
    have hl : ∀ l : Ω →ₗ[k] k, ∀ i, l (g i) = 0 := by
      intro l
      have h1 := lam_mem I hmem l
      rw [map_sum] at h1
      simp only [lam_map_smul] at h1
      have h2 : Ideal.Quotient.mkₐ k I (∑ i, l (g i) • v i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [map_sum] at h2
      have h3 : ∑ i, l (g i) • b i = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hvb i]
        exact (_root_.map_smul (Ideal.Quotient.mkₐ k I) (l (g i)) (v i)).symm
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h3
    intro i
    exact (Module.forall_dual_apply_eq_zero_iff k (g i)).mp fun l => hl l i
  have hle : Module.finrank Ω (quotPiece J n) ≤ r := by
    haveI : FiniteDimensional Ω (Submodule.span Ω (Set.range w)) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range w)
    exact (Submodule.finrank_mono hA).trans ((finrank_range_le_card w).trans (by simp))
  have hge : r ≤ Module.finrank Ω (quotPiece J n) := by
    let w' : Fin r → quotPiece J n := fun i => ⟨w i, hC i⟩
    have : LinearIndependent Ω w' := LinearIndependent.of_comp (quotPiece J n).subtype hB
    simpa using this.fintype_card_le_finrank
  exact le_antisymm hle hge

/-- The extension of a homogeneous ideal along `k ⊆ Ω` is homogeneous. -/
theorem isHom_map {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (I : Ideal (Poly m k)) (hI : IsHom I) :
    IsHom (Ideal.map (MvPolynomial.map (algebraMap k Ω)) I) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hI
  rw [hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨n, hn⟩ := x.2
  refine ⟨n, ?_⟩
  have := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hn
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (this.map _)


end KLOS.Chow.N1.Calc.Emb

end
