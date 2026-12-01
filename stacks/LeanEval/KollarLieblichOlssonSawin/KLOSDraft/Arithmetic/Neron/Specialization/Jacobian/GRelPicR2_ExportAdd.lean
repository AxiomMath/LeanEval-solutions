module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a_Hom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportH3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportLift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportAddCore

set_option maxSynthPendingDepth 3

/-!
# Export: additivity of `cls` for a bundle `PB'` descending the Poincaré bundle of the cover

`PB'` on `T_{A'} ×_{A'} J` whose pullback to the cover `B` (via `prodMap`) is `P.PB`.  At a field
point `ψ : A' → L` choose a field extension `L'/L` and a lift `β : B → L'`; `cls_ψ(b)` and
`cls_β(b)` agree after the injective map `Pic(T_L) → Pic(T_{L'})`, and `cls_β` is additive
(`poincare_hom_main`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec (PtsAt EssFT)
open KLOS.Neron.Spec.G.R2.L4Aux (prodMap)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥]

/-- `PB'` is a descent of the cover bundle: its pullback to the cover is the normalised `P.PB`. -/
def IsDescentOf (P : PoincareData c' π 𝒥) (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) : Prop :=
  pullbackPicardHom (prodMap c' 𝒥 (Algebra.ofId Ab' P.cov.B)) PB' = P.PB

/-- Every injective field point `ψ : A' → L` lifts to a point `β : B → L'` of the cover over a
finite field extension `ρ : L → L'`.  (For a non-injective `ψ` with `ψ a = 0` this is false, since
`a` is a unit in `B`.) -/
theorem exists_lift_cover (P : PoincareData c' π 𝒥) {L : Type u} [Field L]
    (ψ : Ab' →+* L) (hψ : Function.Injective ψ) :
    ∃ (L' : Type u) (_ : Field L') (ρ : L →+* L') (β : P.cov.B →+* L'),
      β.comp (algebraMap Ab' P.cov.B) = ρ.comp ψ ∧
        @Module.Finite L L' _ _ ρ.toAlgebra.toModule := by
  haveI := P.cov.isDomain
  exact exists_finite_lift P.cov.a ψ (by
    intro h0
    exact P.cov.ha (hψ (h0.trans (map_zero ψ).symm)))

/-- Base change of `cls` along a field extension `ρ : L → M`. -/
theorem clsFor_baseChange {R : Type u} [CommRing R] [Algebra Ab' R]
    (PB : (prodScheme c' π 𝒥 R).picardGroup) {L M : Type u} [Field L] [Field M]
    (β₁ : R →+* L) (ρ : L →+* M) (β₂ : R →+* M) (ψ₁ : Ab' →+* L) (ψ₂ : Ab' →+* M)
    (h1 : β₁.comp (algebraMap Ab' R) = ψ₁) (h2 : ρ.comp ψ₁ = ψ₂) (h4 : β₂ = ρ.comp β₁)
    (h3 : β₂.comp (algebraMap Ab' R) = ψ₂) (b : PtsAt 𝒥 ψ₁) :
    clsFor c' π 𝒥 PB β₂ ψ₂ h3 (PtsAt.map 𝒥 ρ h2 b) =
      pullbackPicardHom (baseFibreMap c' π ρ h2) (clsFor c' π 𝒥 PB β₁ ψ₁ h1 b) := by
  subst h4 h1 h2
  exact cls_map c' π 𝒥 PB β₁ ρ b _ rfl

/-- `cls` of the cover bundle `P.PB` at `γ` is `cls` of `PB'` at `γ ∘ (A' → B)`. -/
theorem clsFor_cover (P : PoincareData c' π 𝒥) (PB' : (prodScheme c' π 𝒥 Ab').picardGroup)
    (hPB : IsDescentOf c' 𝒥 P PB') {L' : Type u} [Field L'] (γ : P.cov.B →+* L')
    (ψ' : Ab' →+* L') (hψ' : γ.comp (algebraMap Ab' P.cov.B) = ψ') (b : PtsAt 𝒥 ψ')
    (h2 : (γ.comp (algebraMap Ab' P.cov.B)).comp (algebraMap Ab' Ab') = ψ') :
    clsFor c' π 𝒥 P.PB γ ψ' hψ' b =
      clsFor c' π 𝒥 PB' (γ.comp (algebraMap Ab' P.cov.B)) ψ' h2 b := by
  subst hψ'
  have := L4Aux.clsFor_eq c' 𝒥 PB' (Algebra.ofId Ab' P.cov.B) γ _ rfl rfl b
  unfold IsDescentOf at hPB
  rw [hPB] at this
  exact this.symm

/-- **Additivity** of `cls` of the descended bundle at every field point. -/
theorem cls_add_of_descent [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] [IsProper π]
    (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) (hPB : IsDescentOf c' 𝒥 P PB')
    {L : Type u} [Field L] (ψ : Ab' →+* L) (b b' : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) (b * b') =
      clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b +
        clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) b' := by
  refine cls_add_of_generic c' 𝒥 h PB' ?_ ψ b b'
  intro L _ ψ hinj hess b b'
  obtain ⟨L', _, ρ, β, hβ, hfin⟩ := exists_lift_cover c' 𝒥 P ψ hinj
  have hρ : ρ.comp ψ = β.comp (algebraMap Ab' P.cov.B) := hβ.symm
  have hρinj : Function.Injective ρ := ρ.injective
  have hψ'inj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact hρinj.comp hinj
  have hψ'ess : EssFT (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact essFT_comp ψ ρ hess (essFT_of_finite ρ hfin)
  have hadd := (P.generic β hψ'inj hψ'ess).2.1 (PtsAt.map 𝒥 ρ hρ b) (PtsAt.map 𝒥 ρ hρ b')
  have hc : ∀ x : PtsAt 𝒥 ψ,
      cls c' π 𝒥 P.PB β (PtsAt.map 𝒥 ρ hρ x) =
        pullbackPicardHom (baseFibreMap c' π ρ hρ)
          (clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) x) := by
    intro x
    have e1 := clsFor_cover c' 𝒥 P PB' hPB β _ rfl (PtsAt.map 𝒥 ρ hρ x) rfl
    have e2 := clsFor_baseChange c' 𝒥 PB' ψ ρ (β.comp (algebraMap Ab' P.cov.B)) ψ
      (β.comp (algebraMap Ab' P.cov.B)) (RingHom.comp_id ψ) hρ hβ rfl x
    exact e1.trans e2
  apply injective_pullbackPicardHom_baseFibreMap c' π ρ hρ
  rw [map_add, ← hc, ← hc, ← hc, map_mul]
  exact hadd

end KLOS.Neron.Spec.G.R2.Export

end
