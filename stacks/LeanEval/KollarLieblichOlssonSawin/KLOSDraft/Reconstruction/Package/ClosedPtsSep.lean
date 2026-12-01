module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSectionsCotangent
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# Stacks 0FD5 for the sheaf models (separation of `z` from the other points)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Ample
open scoped Stacks.ModuleStalk Stacks.FinGenFromCover

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {D E : Div X}

open Stacks.Ample in
/-- The germ of the image of a global section under an isomorphism vanishes iff the germ of the
section does. -/
theorem germ_iso_mem_maximalSmul_iff {M N : X.Modules} (φ : M ≅ N) (x : X) (s : Γ(M, ⊤)) :
    (N.presheaf.Γgerm x).hom ((φ.hom.val.app (Opposite.op ⊤)).hom s) ∈ Stacks.ModuleStalk.maximalSmul N x ↔
      (M.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul M x := by
  rw [← Stacks.ModuleStalk.mem_maximalSmul_mapFun_iff φ x, Stacks.ModuleStalk.mapFun_Γgerm]
  rfl


section Sub

variable [IsNormal X] [hOD : Stacks.Ample.IsInvertibleModule X (OD D)] (hD : D.IsLocPrincipal)
  (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D))

/-- The identification `𝒪(D)^{⊗ m} ≅ M_m` of the canonical tensor power with the model of `𝒪(mD)`. -/
def modelIso (m : ℕ) (hm : 1 ≤ m) :
    Stacks.Ample.tensorPowModule X (OD D) (m : ℤ) ≅ (hmodel m hm).toSheafModel.M :=
  (OD_tensorPow hD m).some ≪≫ (hmodel m hm).toSheafModel.isoOD.symm

variable (z : X) (hz : IsClosed ({z} : Set X))

/-- The ideal sheaf of the reduced closed point `z`. -/
def ptIdeal : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (⟨({z} : Set X), hz⟩ : TopologicalSpace.Closeds X)

theorem coe_support_ptIdeal : ((ptIdeal z hz).support : Set X) = {z} :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- The sections `V_m` of `𝒪(D)^{⊗ m}` vanishing at the reduced point `z` (Stacks 0FD5) embed
`κ`-linearly in `L κ (m • D)` through the models. -/
def theta (m : ℕ) (hm : 1 ≤ m) :
    Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g (ptIdeal z hz) (OD D) (m : ℤ) →ₗ[κ]
      L κ (m • D) :=
  ((hmodel m hm).toSheafModel.eLin.symm.toLinearMap ∘ₗ
    ((ModuleCat.restrictScalars (Stacks.Bertini.baseRingHom κ S.g)).map
      ((modelIso hD hmodel m hm).hom.val.app (Opposite.op ⊤))).hom) ∘ₗ Submodule.subtype _

variable {z hz}

theorem e_theta (m : ℕ) (hm : 1 ≤ m) (v) :
    (hmodel m hm).toSheafModel.e (theta hD hmodel z hz m hm v) =
      ((modelIso hD hmodel m hm).hom.val.app (Opposite.op ⊤)).hom
        ((v : Stacks.Bertini.globalSections κ S.g (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ))) :
          Γ(Stacks.Ample.tensorPowModule X (OD D) (m : ℤ), ⊤)) :=
  (hmodel m hm).toSheafModel.eLin.apply_symm_apply _

theorem theta_mem_vanishAt (m : ℕ) (hm : 1 ≤ m) (v) :
    theta hD hmodel z hz m hm v ∈ (hmodel m hm).toSheafModel.vanishAt z := by
  rw [SheafModel.mem_vanishAt_iff_germ, e_theta]
  have hz' : z ∈ ((ptIdeal z hz).support : Set X) := by rw [coe_support_ptIdeal]; rfl
  exact (germ_iso_mem_maximalSmul_iff (modelIso hD hmodel m hm) z _).mpr
    (Stacks.SectionsVanishingOnSubscheme.Γgerm_mem_maximalSmul_of_mem_vanishingSections κ S.g
      (ptIdeal z hz) (OD D) (m : ℤ) z hz' v)

theorem theta_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (theta hD hmodel z hz m hm) := by
  intro v w h
  have h1 := congrArg (hmodel m hm).toSheafModel.e h
  rw [e_theta, e_theta] at h1
  set ψ := modelIso hD hmodel m hm
  have hinv : ∀ a, (ψ.inv.val.app (Opposite.op ⊤)).hom ((ψ.hom.val.app (Opposite.op ⊤)).hom a) = a :=
    fun a => by
      have := congrArg (fun f => ((f.val.app (Opposite.op ⊤)).hom a)) ψ.hom_inv_id
      exact this
  have h2 := congrArg (fun a => (ψ.inv.val.app (Opposite.op ⊤)).hom a) h1
  beta_reduce at h2
  exact Subtype.ext ((hinv _).symm.trans (h2.trans (hinv _)))

include hD hmodel in
/-- `𝒪(D)` is ample (it is isomorphic to the model of `𝒪(D)`). -/
theorem isAmple_OD : Stacks.Ample.IsAmple X (OD D) := by
  have hD1 : ((1 : ℕ) • D).IsLocPrincipal := by rwa [one_smul]
  haveI := OD_isInvertibleModule hD1
  have hamp1 : Stacks.Ample.IsAmple X (hmodel 1 le_rfl).toSheafModel.M :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mp (hmodel 1 le_rfl).isAmple
  exact (Stacks.RelativeVeryAmple.isAmple_congr (OD ((1 : ℕ) • D)) (OD D)
      (eqToIso (congrArg OD (one_smul ℕ D)))).mp
      ((Stacks.RelativeVeryAmple.isAmple_congr _ _ (hmodel 1 le_rfl).toSheafModel.isoOD).mp hamp1)

/-- Stacks 0FD5 (generation off `z`): for `m ≫ 0`, for every `x ≠ z` some section in `V_m` does not
vanish at `x`. -/
theorem exists_theta_nonvanishing :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m → ∀ x : X, x ≠ z →
      ∃ v, theta hD hmodel z hz m hm v ∉ (hmodel m hm).toSheafModel.vanishAt x := by
  classical
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  have hamp := isAmple_OD hD hmodel
  obtain ⟨n₀, hn₀⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport κ S.g
    (ptIdeal z hz) (OD D) hamp
  refine ⟨n₀.toNat, fun m hm hmn x hx => ?_⟩
  have hgen := hn₀ (m : ℤ) (by omega) x
    (by show x ∉ ((ptIdeal z hz).support : Set X); rw [coe_support_ptIdeal]; simpa using hx)
  have hex : ∃ v : Stacks.SectionsVanishingOnSubscheme.vanishingSections κ S.g (ptIdeal z hz)
      (OD D) (m : ℤ),
      ((Stacks.Ample.tensorPowModule X (OD D) (m : ℤ)).presheaf.Γgerm x).hom
        ((v : Stacks.Bertini.globalSections κ S.g (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ))) :
          Γ(Stacks.Ample.tensorPowModule X (OD D) (m : ℤ), ⊤)) ∉
        Stacks.ModuleStalk.maximalSmul (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ)) x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := Stacks.SectionProduct.exists_notMem_maximalSmul
      (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ)) x
    refine hw (Stacks.SectionsVanishingOnSubscheme.mem_of_mem_span_ringStalk
      (M := Stacks.Ample.tensorPowModule X (OD D) (m : ℤ)) (x := x)
      (Stacks.ModuleStalk.maximalSmul (Stacks.Ample.tensorPowModule X (OD D) (m : ℤ)) x) ?_
      (by rw [hgen]; exact Submodule.mem_top))
    rintro _ ⟨v, rfl⟩
    exact hcon v
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, fun h => hv ?_⟩
  rw [SheafModel.mem_vanishAt_iff_germ, e_theta] at h
  exact (germ_iso_mem_maximalSmul_iff (modelIso hD hmodel m hm) x _).mp h

end Sub

end KLOS

end
