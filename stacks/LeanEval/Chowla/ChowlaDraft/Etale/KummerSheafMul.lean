module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Bridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Monoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleInverseImageMonoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Multiplicativity of the Kummer sheaf `kummerSheafN`

`L_{ab} ≅ L_a ⊗ L_b` for units `a, b` of a connected noetherian ring `R` with `2` invertible,
with `ZMod ℓ` coefficients.  This is `KummerBridge.nonempty_kummerSheaf_mul_iso`, transported to
`kummerSheafN` and level `ℓ` (`ℓ ^ (0 + 1) = ℓ`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

section InverseImageTensor

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal

/-- **The inverse image commutes with the tensor product**: `f⁻¹(A ⊗ B) ≅ f⁻¹A ⊗ f⁻¹B`. -/
def etaleModuleInverseImageTensorIso (Λ : Type) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A B : EtaleModules.{u, 0} Λ Y) :
    (etaleModuleInverseImage.{u, 0} Λ f).obj (((etaleModuleTensor.{u, 0} Λ Y).obj A).obj B) ≅
      ((etaleModuleTensor.{u, 0} Λ X).obj ((etaleModuleInverseImage.{u, 0} Λ f).obj A)).obj
        ((etaleModuleInverseImage.{u, 0} Λ f).obj B) :=
  (Functor.Monoidal.μIso (etaleModuleInverseImage.{u, 0} Λ f) A B).symm

end InverseImageTensor

section Mul

variable {R : Type u} [CommRing R] [ConnectedSpace (Spec (.of R))] [IsNoetherian (Spec (.of R))]

/-- **Multiplicativity of the Kummer sheaf (level `ℓ`)**: for units `a, b` of `R` with `2` invertible, `𝓚_N(a b) ≅ 𝓚_N(a) ⊗ 𝓚_N(b)` for the Kummer sheaves of Sawin–Shusterman §2, where `N = ℓ`. -/
theorem nonempty_kummerSheafN_mul_iso_aux (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) (hN : ℓ ^ (0 + 1) = N)
    (h2 : IsUnit (2 : R)) {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Nonempty (kummerSheafN N (a * b) ≅
      ((etaleModuleTensor.{u, 0} (ZMod N) (Spec (.of R))).obj (kummerSheafN N a)).obj
        (kummerSheafN N b)) := by
  subst hN
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small.{u} ({Spec (.of R)} : Set Scheme.{u})
  have hX : B.Contains (Spec (.of R)) := hB _ (by simp)
  let x : GeometricPoint (Spec (.of R)) :=
    GeometricPoint.ofPoint _ (Classical.choice (ConnectedSpace.toNonempty (α := Spec (.of R))))
  obtain ⟨e⟩ := ChowlaDraft.KummerBridge.nonempty_kummerSheaf_mul_iso B hX x ℓ b h2 ha hb
  obtain ⟨e₁⟩ := nonempty_kummerSheaf_iso_kummerSheafN B hX x ℓ (a * b)
  obtain ⟨e₂⟩ := nonempty_kummerSheaf_iso_kummerSheafN B hX x ℓ a
  obtain ⟨e₃⟩ := nonempty_kummerSheaf_iso_kummerSheafN B hX x ℓ b
  letI := Stacks.EtaleCohomology.etaleModuleMonoidalCategory.{u, 0}
    (ZMod (ℓ ^ (0 + 1))) (Spec (.of R))
  exact ⟨e₁.symm ≪≫ e ≪≫ MonoidalCategory.tensorIso e₂ e₃⟩

/-- `L_{ab} ≅ L_a ⊗ L_b` (`ZMod ℓ` coefficients). -/
theorem nonempty_kummerSheafN_mul_iso (ℓ : ℕ) [Fact ℓ.Prime]
    (h2 : IsUnit (2 : R)) {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Nonempty (kummerSheafN ℓ (a * b) ≅
      ((etaleModuleTensor.{u, 0} (ZMod ℓ) (Spec (.of R))).obj (kummerSheafN ℓ a)).obj
        (kummerSheafN ℓ b)) :=
  nonempty_kummerSheafN_mul_iso_aux ℓ ℓ (by simp) h2 ha hb

end Mul

end ChowlaAndTwinPrimeOverFqT
