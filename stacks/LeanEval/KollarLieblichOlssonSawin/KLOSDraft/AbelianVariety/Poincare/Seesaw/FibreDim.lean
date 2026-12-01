module

public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Transport

set_option maxSynthPendingDepth 3

/-!
# The fibrewise `H⁰` of a trivial module is a line

Degree zero of the Čech complex of a module trivialized on a proper geometrically integral fibre
over a field `K`: the kernel of `d⁰` after base change to `K` is one dimensional.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open AlgebraicGeometry.Cube Openness Stacks.Cech
open scoped TensorProduct

universe u

namespace KLOS.Seesaw

section Generic

variable {A K : Type u} [CommRing A] [Field K] (φ : A →+* K) {Z Z' : Scheme.{u}}
  (h : Z ⟶ Spec (.of A)) [IsSeparated h] (h' : Z' ⟶ Spec (.of K)) (g : Z' ⟶ Z)
  (hsq : IsPullback g h' h (Spec.map (CommRingCat.ofHom φ))) (L : Z.Modules) [L.IsQuasicoherent]
  {I : Type u} [Finite I] (U : I → Z.Opens) (hUa : ∀ i, IsAffineOpen (U i))

include hsq hUa in
theorem finrank_ker_bcMap_eq_one [IsProper h'] [GeometricallyIntegral h']
    (hU : (⊤ : Z.Opens) = ⨆ i, U i)
    (τ : (Scheme.Modules.pullback g).obj L ≅ SheafOfModules.unit _) :
    Module.finrank K (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} φ).map
      ((alternatingCechModuleComplex h U L).d 0 1)).hom) = 1 := by
  let D := cechBaseChangeData φ h h' g hsq L U hUa (fun i => g ⁻¹ᵁ U i) (Equiv.refl _)
    (fun _ => rfl)
  have stepA : Module.finrank K (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} φ).map
      ((alternatingCechModuleComplex h U L).d 0 1)).hom) =
      Module.finrank K (LinearMap.ker ((alternatingCechModuleComplex h' (fun i => g ⁻¹ᵁ U i)
        ((Scheme.Modules.pullback g).obj L)).d 0 1).hom) := by
    refine (finrank_ker_eq_of_comm _ _
      (HomologicalComplex.Hom.isoApp D.alternatingIso 0).toLinearEquiv
      (HomologicalComplex.Hom.isoApp D.alternatingIso 1).toLinearEquiv ?_).symm
    intro m
    exact (congrArg (fun ψ => ψ.hom m) (D.alternatingIso.hom.comm 0 1)).symm.symm
  rw [stepA]
  let MM := (Scheme.Modules.pullback g).obj L
  let U' : I → Z'.Opens := fun i => g ⁻¹ᵁ U i
  have hUW' : ∀ i, U' i ≤ ⊤ := fun _ => le_top
  have hcov' : (⊤ : Z'.Opens) ≤ ⨆ i, U' i :=
    (Stacks.AlgebraicGeometry.ProperFlatGlobalSections.top_eq_iSup_preimage g U hU).le
  letI := sectionsModule h' MM ⊤
  letI := cochainModule h' U' MM 0
  letI := cochainModule h' U' MM 1
  have hker : LinearMap.range (sectionsToAlternatingₗ h' U' MM hUW') =
      LinearMap.ker (alternatingCechModuleD h' U' MM 0) :=
    range_sectionsToAlternatingₗ h' U' MM hUW' hcov'
  have hinj := sectionsToAlternatingₗ_injective h' U' MM hUW' hcov'
  have hbij : Function.Bijective (baseRingHom h' ⊤).hom := by
    have hiso := isIso_globalSections_of_geometricallyIntegral K h'
    have e : baseRingHom h' ⊤ = (Scheme.ΓSpecIso (.of K)).inv ≫ h'.appTop := by
      simp only [baseRingHom, globalRingHom, Scheme.ΓSpecIso_inv]
      have hid : ∀ (h : (⊤ : Z'.Opens) ≤ ⊤), Z'.presheaf.map (homOfLE h).op = 𝟙 _ := fun h => by
        rw [show homOfLE h = 𝟙 (⊤ : Z'.Opens) from rfl, op_id, Z'.presheaf.map_id]
      rw [hid]
      exact Category.comp_id _
    rw [e]
    exact (ConcreteCategory.isIso_iff_bijective _).1 hiso
  obtain ⟨τ1, hτ1⟩ : ∃ τ1 : Γ(MM, ⊤), τ.hom.val.app (op ⊤) τ1 = (1 : Γ(Z', ⊤)) :=
    ⟨τ.inv.val.app (op ⊤) (1 : Γ(Z', ⊤)),
      congrArg (fun ψ => ψ.val.app (op ⊤) (1 : Γ(Z', ⊤))) τ.inv_hom_id⟩
  have hτbij : Function.Bijective (τ.hom.val.app (op ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (Stacks.SheafOfModules.isIso_val_app_of_iso τ (op ⊤))
  have hv0 : sectionsToAlternatingₗ h' U' MM hUW' τ1 ∈
      LinearMap.ker (alternatingCechModuleD h' U' MM 0) := by
    rw [← hker]; exact ⟨τ1, rfl⟩
  let v : LinearMap.ker ((alternatingCechModuleComplex h' U' MM).d 0 1).hom :=
    ⟨sectionsToAlternatingₗ h' U' MM hUW' τ1, hv0⟩
  have hv : v ≠ 0 := by
    intro h0
    have h1 : sectionsToAlternatingₗ h' U' MM hUW' τ1 = 0 := congrArg Subtype.val h0
    have h2 : τ1 = 0 := hinj (h1.trans (map_zero _).symm)
    have h3 : (1 : Γ(Z', ⊤)) = 0 := by
      rw [← hτ1, h2]; exact (τ.hom.val.app (op ⊤)).hom.map_zero
    have h4 : (baseRingHom h' ⊤).hom 1 = (baseRingHom h' ⊤).hom 0 := by
      rw [map_one, map_zero]; exact h3
    exact one_ne_zero (hbij.1 h4)
  refine (finrank_eq_one_iff_of_nonzero' v hv).2 fun w => ?_
  have hw : w.1 ∈ LinearMap.range (sectionsToAlternatingₗ h' U' MM hUW') := by
    rw [hker]; exact w.2
  obtain ⟨σ, hσ⟩ := hw
  obtain ⟨c, hc⟩ := hbij.2 (τ.hom.val.app (op ⊤) σ)
  have hσc : σ = c • τ1 := by
    apply hτbij.1
    have : τ.hom.val.app (op ⊤) (c • τ1) = (baseRingHom h' ⊤).hom c := by
      refine ((τ.hom.val.app (op ⊤)).hom.map_smul ((baseRingHom h' ⊤).hom c) τ1).trans ?_
      rw [hτ1]
      show (baseRingHom h' ⊤).hom c * (1 : Γ(Z', ⊤)) = _
      exact mul_one _
    rw [this, hc]
  refine ⟨c, Subtype.ext ?_⟩
  rw [← hσ, hσc, map_smul]
  rfl

end Generic

end KLOS.Seesaw
end
