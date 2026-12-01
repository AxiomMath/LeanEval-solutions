module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulAbs
public import StacksFrontier.AlgebraicGeometry.Modules.KoszulCosection
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSectionKoszul.KoszulCosectionResolution

set_option maxSynthPendingDepth 3

/-!
# The Koszul complex of a cosection of a module, resolving a closed subscheme

From the stalkwise criterion of `StacksDraft` we extract the two facts needed for the Koszul
filtration: exactness of `⋀^{q+2} ℰ ⟶ ⋀^{q+1} ℰ ⟶ ⋀^q ℰ` for all `q`, and
`Im(⋀¹ℰ ⟶ ⋀⁰ℰ) ≅ ℐ_i`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {Y : Scheme.{u}} (ℰ : Y.Modules) (φ : ℰ ⟶ SheafOfModules.unit Y.ringCatSheaf)

theorem koszul_exact_sc (hA : ∀ n : ℕ, (koszulChainComplex ℰ φ).ExactAt (n + 1)) (q : ℕ) :
    (ShortComplex.mk ((koszulChainComplex ℰ φ).d (q + 2) (q + 1))
      ((koszulChainComplex ℰ φ).d (q + 1) q) ((koszulChainComplex ℰ φ).d_comp_d _ _ _)).Exact :=
  (HomologicalComplex.exactAt_iff' _ (q + 1 + 1) (q + 1) q (by simp) (by simp)).1 (hA q)

variable {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]

theorem koszul_image_iso_idealSheaf
    (hH : ∀ (x : Y) (U : Y.Opens) (hx : x ∈ U) (a : Γ(Y, U)),
      TopCat.Presheaf.germ ((Scheme.Modules.pushforward i).obj
          (SheafOfModules.unit Z.ringCatSheaf)).val.presheaf U x hx
          ((ClosedImmersionCoherentImage.unitToPushforwardUnit i).val.app (Opposite.op U) a) = 0 ↔
        TopCat.Presheaf.germ Y.sheaf.obj U x hx a ∈ LinearMap.range (koszulStalkDual φ x)) :
    Nonempty (Abelian.image (koszulDifferential ℰ φ 0) ≅
      Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) := by
  obtain ⟨hφ, hex⟩ := Stacks.Chow.exact_unitToPushforwardUnit φ i hH
  let β := (SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit
  let ε := ClosedImmersionCoherentImage.unitToPushforwardUnit i
  let α := (SheafOfModules.algebras _ ℰ).exteriorGeneratorIso
  have hkey : α.hom ≫ koszulDifferential ℰ φ 0 ≫ β.hom = φ :=
    (congrArg (· ≫ koszulDifferential ℰ φ 0 ≫ β.hom)
      (SheafOfModules.algebras _ ℰ).exteriorGeneratorIso_hom).trans
      (exteriorGenerator_comp_koszulDifferential_zero ℰ φ)
  have hd : koszulDifferential ℰ φ 0 ≫ β.hom = α.inv ≫ φ :=
    (Iso.inv_hom_id_assoc α _).symm.trans (congrArg (α.inv ≫ ·) hkey)
  have hε : koszulDifferential ℰ φ 0 ≫ β.hom ≫ ε = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) hd).trans
      ((Category.assoc _ _ _).trans ((congrArg (α.inv ≫ ·) hφ).trans comp_zero)))
  let e : ShortComplex.mk (koszulDifferential ℰ φ 0) (β.hom ≫ ε) hε ≅ ShortComplex.mk φ ε hφ :=
    ShortComplex.isoMk α.symm β (Iso.refl _) hd.symm (by simp)
  have hex2 := (ShortComplex.exact_iff_of_iso e).2 hex
  exact ⟨imageIsoKernelOfExact _ hex2 ≪≫ kernelIsIsoComp β.hom ε⟩

end KLOS.Lsim.Dense

end
