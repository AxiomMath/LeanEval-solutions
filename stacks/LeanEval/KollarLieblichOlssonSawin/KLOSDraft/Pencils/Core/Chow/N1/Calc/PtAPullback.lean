module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.PreimageIrreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms

set_option maxSynthPendingDepth 3

/-!
# `X_{Ω'} = X_Ω ×_{ℙ^m_Ω} ℙ^m_{Ω'}`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

open KLOS.Chow.N1 KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

theorem jA_comp_projModelToSpec (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m)
    (A : Type u) [CommRing A] [Algebra k A] :
    jA ι hf A ≫ projModelToSpec A m = pullback.snd f (specOver k A) := by
  unfold jA
  exact (isPullback_projModelToSpec k A m (algebraMap k A)).lift_fst _ _ _

/-- The square `X_B → X_A`, `ℙ_B → ℙ_A` is cartesian. -/
theorem isPullback_jA (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m)
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    IsPullback (xmap f φ) (jA ι hf B) (jA ι hf A) (projModelMap m φ.toRingHom) := by
  refine IsPullback.of_bot (v₂₁ := projModelToSpec B m) (v₂₂ := projModelToSpec A m)
    (h₃₁ := Spec.map (CommRingCat.ofHom φ.toRingHom)) ?_ (jA_natural ι hf φ).symm
    (isPullback_projModelToSpec A B m φ.toRingHom).flip
  rw [jA_comp_projModelToSpec, jA_comp_projModelToSpec]
  exact isPullback_xmap φ

/-- Points of `ℙ_B` over `jA w` lift to points of `X_B` over `w`. -/
theorem exists_point_over (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m)
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (w : XA f A) (q : PS m B)
    (hq : (projModelMap m φ.toRingHom).base q = (jA ι hf A).base w) :
    ∃ w' : XA f B, xmap f φ w' = w ∧ (jA ι hf B).base w' = q := by
  have hpb := isPullback_jA ι hf φ
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := jA ι hf A) (g := projModelMap m φ.toRingHom) w q hq.symm
  refine ⟨hpb.isoPullback.inv z, ?_, ?_⟩
  · rw [← hz1]
    have := hpb.isoPullback_inv_fst
    exact congrArg (fun g => g.base z) this
  · rw [← hz2]
    have := hpb.isoPullback_inv_snd
    exact congrArg (fun g => g.base z) this

end KLOS.Chow.N1.Calc.BaseChange

end
