module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilBridge
public import StacksFrontier.AlgebraicGeometry.Cube.GeometricallyIntegralProduct

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: the bridge (D3), specialised to `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂`
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

open scoped MonObj

variable {L : Type u} [Field L] {X A : Over (Spec (.of L))} [GrpObj A] [IsAbelianVariety L A]
  [IsSmoothVariety L X.hom] [GeometricallyIntegral X.hom] {U : X.left.Opens} {f₀ : (U : Scheme.{u}) ⟶ A.left}
  (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom)

instance dP_isIntegral : IsIntegral (dP X) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst X.hom X.hom ≫ X.hom)

example : LocallyOfFinitePresentation A.hom := inferInstance
example : IsSeparated A.hom := inferInstance

theorem dΦ₀_comp (hf₀ : f₀ ≫ A.hom = U.ι ≫ X.hom) :
    dΦ₀ hf₀ ≫ A.hom = (dN₀ X U).ι ≫ pullback.fst X.hom X.hom ≫ X.hom :=
  Over.w (da₁ hf₀ * (da₂ hf₀)⁻¹)

theorem dN₀_nonempty (hU : (U : Set X.left).Nonempty) : ((dN₀ X U : (dP X).Opens) : Set (dP X)).Nonempty :=
  hU.elim fun y hy => ⟨dδ X y, dδ_mem hy⟩

theorem dΦ₀_delta_mem {V : A.left.Opens} (hVe : ∀ s : Spec (.of L), η[A].left s ∈ V)
    {y : X.left} (hy : y ∈ U) : dΦ₀ hf₀ ⟨dδ X y, dδ_mem hy⟩ ∈ V := by
  have h : dΦ₀ hf₀ (dδU U ⟨y, hy⟩) = η[A].left (X.hom y) :=
    congrArg (fun g => g ⟨y, hy⟩) (dδU_comp_dΦ₀ hf₀)
  have e : dδU U ⟨y, hy⟩ = ⟨dδ X y, dδ_mem hy⟩ := by
    apply Subtype.ext
    exact congrArg (fun g => g ⟨y, hy⟩) (dδU_ι U)
  rw [e] at h
  rw [h]
  exact hVe _

/-- (D3a) for `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂`. -/
theorem dbridge_mem_localSubring {V : A.left.Opens} (hV : IsAffineOpen V)
    (hVe : ∀ s : Spec (.of L), η[A].left s ∈ V) (hU : (U : Set X.left).Nonempty)
    {ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X))}
    (hρ : genMap (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec)
    {y : X.left} (hy : y ∈ U) (r : Γ(A.left, V)) : ρ r ∈ localSubring (dP X) (dδ X y) :=
  bridge_mem_localSubring (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) hV hρ (dδ X y) (dδ_mem hy)
    (dΦ₀_delta_mem hf₀ hVe hy) r

/-- Existence of the generic ring map `ρ0 : Γ(A, V) ⟶ K(P)`. -/
theorem dexists_genRingMap {V : A.left.Opens} (hV : IsAffineOpen V)
    (hVe : ∀ s : Spec (.of L), η[A].left s ∈ V) (hU : (U : Set X.left).Nonempty) :
    ∃ ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X)),
      genMap (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec := by
  obtain ⟨y, hy⟩ := hU
  exact exists_genRingMap (dN₀ X U) (dN₀_nonempty ⟨y, hy⟩) (dΦ₀ hf₀) hV
    ⟨dδ X y, dδ_mem hy, dΦ₀_delta_mem hf₀ hVe hy⟩

/-- (D3b) for `Φ₀ = f₀ ∘ pr₁ − f₀ ∘ pr₂`. -/
theorem dexists_extension_of_mem_localSubring {V : A.left.Opens} (hV : IsAffineOpen V)
    (hU : (U : Set X.left).Nonempty)
    {ρ : Γ(A.left, V) ⟶ (dP X).presheaf.stalk (genericPoint (dP X))}
    (hρ : genMap (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) = Spec.map ρ ≫ hV.fromSpec)
    (w : dP X) (hw : ∀ r, ρ r ∈ localSubring (dP X) w) :
    ∃ (N : (dP X).Opens) (_ : w ∈ N) (Ψ : (N : Scheme.{u}) ⟶ A.left),
      Ψ ≫ A.hom = N.ι ≫ (pullback.fst X.hom X.hom ≫ X.hom) ∧
      (dP X).homOfLE (inf_le_left : N ⊓ dN₀ X U ≤ N) ≫ Ψ =
        (dP X).homOfLE (inf_le_right : N ⊓ dN₀ X U ≤ dN₀ X U) ≫ dΦ₀ hf₀ :=
  exists_extension_of_mem_localSubring (dN₀ X U) (dN₀_nonempty hU) (dΦ₀ hf₀) hV
    (pullback.fst X.hom X.hom ≫ X.hom) A.hom (dΦ₀_comp hf₀) hρ w hw

end KLOS.AV

end
