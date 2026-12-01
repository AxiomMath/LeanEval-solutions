module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation

set_option maxSynthPendingDepth 3

/-!
# Isomorphic curves have isomorphic endomorphism rings, compatible with Frobenius (helper for L-P7c)

A degree-one isogeny `θ : W₁ → W₂` has an inverse `χ`, and `f ↦ θ f χ` is a ring isomorphism
`End W₁ ≃+* End W₂` sending the Frobenius of `W₁` to that of `W₂`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- conjugation by mutually inverse morphisms `t : W₁ → W₂`, `c : W₂ → W₁`. -/
def conjEquivOf (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) : Hom W₁ W₁ ≃+* Hom W₂ W₂ :=
  { toFun := fun f => t.comp (f.comp c)
    invFun := fun g => c.comp (g.comp t)
    left_inv := fun f => by
      simp only [Hom.comp_assoc, hct, Hom.comp_id]
      rw [← Hom.comp_assoc, hct, Hom.id_comp]
    right_inv := fun g => by
      simp only [Hom.comp_assoc, htc, Hom.comp_id]
      rw [← Hom.comp_assoc, htc, Hom.id_comp]
    map_mul' := fun f g => by
      simp only [Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc c t, hct, Hom.id_comp]
    map_add' := fun f g => by
      simp only [Hom.add_comp, Hom.comp_add] }

theorem conjEquivOf_apply (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) (f : Hom W₁ W₁) :
    conjEquivOf t c hct htc f = t.comp (f.comp c) := rfl

/-- a degree-one isogeny has mutually inverse `Hom`s. -/
theorem exists_inverse_hom (θ : Isogeny W₁ W₂) (hθ : θ.degree = 1) :
    ∃ c : Hom W₂ W₁, c.comp (Hom.ofIsogeny θ) = Hom.id W₁ ∧
      (Hom.ofIsogeny θ).comp c = Hom.id W₂ := by
  obtain ⟨χ, h1, h2⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one θ hθ
  refine ⟨Hom.ofIsogeny χ, ?_, ?_⟩
  · rw [Hom.ofIsogeny_comp_ofIsogeny, h1, Hom.id_def]
  · rw [Hom.ofIsogeny_comp_ofIsogeny, h2, Hom.id_def]

theorem conjEquivOf_frobenius (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) :
    conjEquivOf t c hct htc (Hom.ofIsogeny (frobeniusIsogeny W₁)) =
      Hom.ofIsogeny (frobeniusIsogeny W₂) := by
  rw [conjEquivOf_apply, ← Hom.comp_assoc, ← Hom.frobenius_comp t, Hom.comp_assoc, htc,
    Hom.comp_id]

theorem index_adjoin_frobenius_eq (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₁)})).toAddSubgroup.index =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₂)})).toAddSubgroup.index := by
  set ε := conjEquivOf t c hct htc
  set φ : Hom W₁ W₁ →ₐ[ℤ] Hom W₂ W₂ := ε.toRingHom.toIntAlgHom
  have hadj : Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₂)} =
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₁)}).map φ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    congr 2
    exact (conjEquivOf_frobenius t c hct htc).symm
  have hsub : (Subalgebra.toSubmodule (Algebra.adjoin ℤ
      {Hom.ofIsogeny (frobeniusIsogeny W₂)})).toAddSubgroup =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ
        {Hom.ofIsogeny (frobeniusIsogeny W₁)})).toAddSubgroup.map ε.toAddEquiv.toAddMonoidHom := by
    rw [hadj]
    ext y
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, Subalgebra.mem_map,
      AddSubgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [hsub]
  exact (AddSubgroup.index_map_equiv _ ε.toAddEquiv).symm

end RamanujanPetersson
