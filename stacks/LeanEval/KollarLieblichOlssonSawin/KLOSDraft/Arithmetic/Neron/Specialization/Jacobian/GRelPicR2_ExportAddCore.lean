module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a_Hom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux

set_option maxSynthPendingDepth 3

/-!
# Additivity of `cls` for a bundle on `T_{A'} ×_{A'} J` from additivity at generic points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec (PtsAt EssFT)
open KLOS.Neron.Spec.G.R2.L4Aux (prodMap omega)
open KLOS.Neron.Spec.G.R2.L3aHom

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥]

open MonoidalCategory CartesianMonoidalCategory in
/-- Additivity of `cls` at all field points follows from additivity at the generic (injective,
essentially finite type) ones. -/
theorem cls_add_of_generic [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] (h : GSetting k Cb U T cb j π)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup)
    (hgen : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L), Function.Injective ψ → EssFT ψ →
      ∀ b b' : PtsAt 𝒥 ψ,
        clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) (b * b') =
          clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b +
            clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b')
    {L : Type u} [Field L] (ψ : Ab' →+* L) (b b' : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) (b * b') =
      clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b +
        clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b' := by
  haveI : IsAbelianScheme (tensorObj 𝒥 𝒥) := KLOS.Neron.isAbelianScheme_tensor 𝒥
  let N : (prodScheme c' π (tensorObj 𝒥 𝒥) Ab').picardGroup :=
    pullbackPicardHom (prodHom c' 𝒥 (MonObj.mul : tensorObj 𝒥 𝒥 ⟶ 𝒥) Ab') PB'
      - pullbackPicardHom (prodHom c' 𝒥 (fst 𝒥 𝒥) Ab') PB'
      - pullbackPicardHom (prodHom c' 𝒥 (snd 𝒥 𝒥) Ab') PB'
  have key : ∀ {L : Type u} [Field L] (γ : Ab' →+* L)
      (b₁ b₂ : PtsAt 𝒥 (γ.comp (algebraMap (Ab') Ab'))),
      pullbackPicardHom (omega (π := π) c' (tensorObj 𝒥 𝒥) γ _ rfl (lift b₁ b₂)) N =
        cls c' π 𝒥 PB' γ (b₁ * b₂) - cls c' π 𝒥 PB' γ b₁ - cls c' π 𝒥 PB' γ b₂ := by
    intro L _ γ b₁ b₂
    simp only [N]
    rw [map_sub, map_sub]
    have hm : lift b₁ b₂ ≫ (MonObj.mul : tensorObj 𝒥 𝒥 ⟶ 𝒥) = b₁ * b₂ := (Hom.mul_def _ _).symm
    have e1 := pb_omega (π := π) c' 𝒥 (MonObj.mul : tensorObj 𝒥 𝒥 ⟶ 𝒥) γ _ rfl (lift b₁ b₂) PB'
    have e2 := pb_omega (π := π) c' 𝒥 (fst 𝒥 𝒥) γ _ rfl (lift b₁ b₂) PB'
    have e3 := pb_omega (π := π) c' 𝒥 (snd 𝒥 𝒥) γ _ rfl (lift b₁ b₂) PB'
    rw [hm] at e1
    have hf : lift b₁ b₂ ≫ fst 𝒥 𝒥 = b₁ := lift_fst _ _
    have hs : lift b₁ b₂ ≫ snd 𝒥 𝒥 = b₂ := lift_snd _ _
    rw [hf] at e2
    rw [hs] at e3
    rw [e1, e2, e3]
    rfl
  have hgen' : ∀ {L : Type u} [Field L] (γ : Ab' →+* L) (ψ : Ab' →+* L)
      (hψ : γ.comp (algebraMap (Ab') Ab') = ψ),
      Function.Injective ψ → EssFT ψ → ∀ b : PtsAt (tensorObj 𝒥 𝒥) ψ,
        pullbackPicardHom (omega (π := π) c' (tensorObj 𝒥 𝒥) γ ψ hψ b) N = 0 := by
    intro L _ γ ψ hψ hi he b
    subst hψ
    have hb : b = lift (b ≫ fst 𝒥 𝒥) (b ≫ snd 𝒥 𝒥) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hb, key, sub_sub, sub_eq_zero]
    exact hgen _ hi he _ _
  have h0 := core_gen c' (tensorObj 𝒥 𝒥) h (D := Ab')
    Function.injective_id N hgen' ψ ψ (RingHom.comp_id ψ) (lift b b')
  have h1 : cls c' π 𝒥 PB' ψ (b * b') - cls c' π 𝒥 PB' ψ b - cls c' π 𝒥 PB' ψ b' = 0 :=
    (key ψ b b').symm.trans h0
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

end KLOS.Neron.Spec.G.R2.Export

end
