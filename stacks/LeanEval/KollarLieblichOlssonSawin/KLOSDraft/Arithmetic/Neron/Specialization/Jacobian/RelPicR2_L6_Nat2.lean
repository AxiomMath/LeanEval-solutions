module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Nat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Spec

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: naturality of the Abel–Jacobi map `ajA`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Nat2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  (h : KLOS.Neron.Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Localization.Away f')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Localization.Away f' →+* L)
      (hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
      β (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      β' (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)

theorem ajCore_natural [CharZero k] {L L' : Type u} [Field L] [Field L']
    (ψt : Localization.Away f' →+* L) (ρ : L →+* L')
    (gd : GalData P ψt) (gd' : GalData P (ρ.comp ψt))
    (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt)
    (hs2 : (ρ.comp ψt) s ≠ 0) (hs2' : (ρ.comp ψt) s' ≠ 0) (hess' : EssFT (ρ.comp ψt))
    (x : Multiplicative (picDegZero (baseFibreπ c' π ψt)))
    (x' : Multiplicative (picDegZero (baseFibreπ c' π (ρ.comp ψt))))
    (hx : pullbackPicardHom (baseFibreMap c' π ρ rfl) (Multiplicative.toAdd x).1 =
      (Multiplicative.toAdd x').1) :
    ajCore h P s s' H3 H4 (ρ.comp ψt) gd' hs2 hs2' hess' x' =
      PtsAt.map 𝒥 ρ rfl (ajCore h P s s' H3 H4 ψt gd hs hs' hess x) := by
  letI : Algebra L L' := ρ.toAlgebra
  obtain ⟨L3, _, a, b, hab', hfin⟩ := exists_compositum (L := L) (M := L') (N := gd.L'')
  have hab : a.comp ρ = b.comp (algebraMap L gd.L'') := hab'
  have hessa : EssFT a := essFT_of_finite a hfin
  have hγ : (b.comp gd.β).comp (algebraMap (Localization.Away f') P.cov.B) =
      (a.comp ρ).comp ψt := by
    rw [RingHom.comp_assoc, gd.hβ, ← RingHom.comp_assoc, ← hab]
  have hγ' : (b.comp gd.β).comp (algebraMap (Localization.Away f') P.cov.B) =
      a.comp (ρ.comp ψt) := hγ
  have e1 : EssFT (a.comp (ρ.comp ψt)) := essFT_comp _ a hess' hessa
  have e1' : EssFT ((a.comp ρ).comp ψt) := e1
  apply ptsMap_injective 𝒥 a rfl
  have c1 := ajCore_char h P s s' H3 H4 ψt gd hs hs' hess (b.comp gd.β) (a.comp ρ) hγ e1' x
  have c2 := ajCore_char h P s s' H3 H4 (ρ.comp ψt) gd' hs2 hs2' hess' (b.comp gd.β) a hγ' e1 x'
  have hn := bTri_natural h P s H3 ψt (ρ.comp ψt) ρ rfl hs hs2 (b.comp gd.β) (a.comp ρ) a rfl
    hγ hγ' e1' e1 rfl x x' hx
  rw [PtsAt.map_map]
  refine c2.trans (hn.symm.trans ?_)
  rw [← c1]
  exact PtsAt.map_id 𝒥 _

end Nat2

end KLOS.Neron.Spec.R2.L6

end
