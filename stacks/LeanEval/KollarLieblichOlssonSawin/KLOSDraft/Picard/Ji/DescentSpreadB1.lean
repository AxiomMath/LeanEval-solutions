module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction

set_option maxSynthPendingDepth 3

/-!
# Zero schemes commute with base change along a field extension (part of `exists_spread_sections`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X₀ : Scheme.{u}}
  (f₀ : X₀ ⟶ Spec (.of k₀)) {Z : Scheme.{u}} (A : Z ⟶ X₀)

/-- The base change square of `A : Z ⟶ X₀` over `k₀ → k` is a pullback. -/
theorem isPullback_bcMap :
    IsPullback (pullback.fst (A ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
      (Lefschetz.bcMap (f := f₀) k A) A (Lefschetz.bcProj f₀ k) := by
  have h1 := IsPullback.of_hasPullback (A ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
  have h2 := IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
  have h3 : IsPullback (Lefschetz.bcMap (f := f₀) k A ≫ Lefschetz.bcStruct f₀ k)
      (pullback.fst (A ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) (A ≫ f₀) := by
    have : Lefschetz.bcMap (f := f₀) k A ≫ Lefschetz.bcStruct f₀ k =
        pullback.snd (A ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) := by
      rw [Lefschetz.bcMap, Lefschetz.bcStruct, pullback.lift_snd]
    rw [this]; exact h1.flip
  exact (IsPullback.of_right h3 (by rw [Lefschetz.bcMap, pullback.lift_fst]) h2.flip).flip

/-- Main assembly: if `J.comap e = I.comap bcProj`, the base change of `V(I)` is isomorphic to
`V(J)` over `e`. -/
theorem exists_iso_of_comap_eq {X : Scheme.{u}} (e : Bertini.baseChange f₀ k ≅ X)
    (I : X₀.IdealSheafData) (J : X.IdealSheafData)
    (h : J.comap e.hom = I.comap (Lefschetz.bcProj f₀ k)) :
    ∃ eZ : Bertini.baseChange (I.subschemeι ≫ f₀) k ≅ J.subscheme,
      eZ.hom ≫ J.subschemeι = Lefschetz.bcMap (f := f₀) k I.subschemeι ≫ e.hom := by
  have hP := isPullback_bcMap f₀ (k := k) I.subschemeι
  refine ⟨hP.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ (I.comapIso (Lefschetz.bcProj f₀ k)).symm ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme h.symm) ≪≫ J.comapIso e.hom ≪≫
    asIso (pullback.snd e.hom J.subschemeι), ?_⟩
  have hsnd : pullback.snd e.hom J.subschemeι ≫ J.subschemeι =
      pullback.fst e.hom J.subschemeι ≫ e.hom := pullback.condition.symm
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [hsnd, Scheme.IdealSheafData.comapIso_hom_fst_assoc,
    ← Category.assoc (eqToHom _) ((J.comap e.hom).subschemeι),
    Stacks.Chow.subschemeι_eqToHom h.symm, Iso.symm_hom,
    Scheme.IdealSheafData.comapIso_inv_subschemeι_assoc]
  rw [pullbackSymmetry_hom_comp_fst_assoc, hP.isoPullback_hom_snd_assoc]

/-- **Zero schemes commute with base change.** If `t ∈ Γ(X, M)` corresponds to `s₀_k` under
`e` and `eL`, the base change of `Z(s₀)` is `Z(t)`, compatibly with the maps to `X`. -/
theorem exists_zeroScheme_iso {X : Scheme.{u}} (e : Bertini.baseChange f₀ k ≅ X)
    (M₀ : X₀.Modules) [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 M₀]
    (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (eL : (Scheme.Modules.pullback e.hom).obj M ≅ Lefschetz.bcModule f₀ k M₀)
    (s₀ : Γ(M₀, ⊤)) (t : Γ(M, ⊤))
    (ht : Scheme.Modules.Hom.app eL.hom ⊤ (pullbackGlobalSections e.hom M t) =
      pullbackGlobalSections (Lefschetz.bcProj f₀ k) M₀ s₀) :
    ∃ eZ : Bertini.baseChange ((Stacks.Divisors.zeroScheme X₀ M₀ s₀).subschemeι ≫ f₀) k ≅
        (Stacks.Divisors.zeroScheme X M t).subscheme,
      eZ.hom ≫ (Stacks.Divisors.zeroScheme X M t).subschemeι =
        Lefschetz.bcMap (f := f₀) k (Stacks.Divisors.zeroScheme X₀ M₀ s₀).subschemeι ≫ e.hom := by
  refine exists_iso_of_comap_eq f₀ e _ _ ?_
  rw [← Stacks.Divisors.zeroScheme_pullback e.hom M t,
    ← Stacks.Divisors.zeroScheme_pullback (Lefschetz.bcProj f₀ k) M₀ s₀]
  exact AlgebraicGeometry.zeroScheme_eq_of_iso eL ht

end KLOS.Ji

end
