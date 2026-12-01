module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.IntegralModel

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The integral model of the quadratic cover character

The quadratic character `ρ_G : π₁ → GL₁(ℚ_ℓ)` is `±1`-valued, so it is already integral, and (as
`GL₁` is abelian) its integral model `integralModel` is the `GL₁(ℤ_ℓ)`-valued
`quadraticIntegralCharacter`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft.QuadraticCover

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)
  [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A))) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `±1`-valued quadratic character of `π₁` with values in `GL₁(ℤ_ℓ)` (the integral model of
`quadraticCoverCharacter`). -/
def quadraticIntegralCharacter :
    EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℤ_[ℓ] :=
  (Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℤ_[ℓ])).toMonoidHom).comp
    (quadraticSign h2 hG x)

/-- Reducing the integral quadratic character from `GL₁(ℤ_ℓ)` to the complex numbers (via the coercion into `ℚ_ℓ`) gives the original quadratic character. -/
lemma map_quadraticIntegralCharacter (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))
      (quadraticIntegralCharacter h2 hG x ℓ σ) = quadraticCoverCharacter h2 hG x ℓ σ := by
  apply Units.ext
  ext i j
  simp [quadraticIntegralCharacter, quadraticCoverCharacter, Matrix.GeneralLinearGroup.map,
    Matrix.scalar_apply, Matrix.diagonal_apply]

/-- The `ℓ`-adic integral quadratic character of the étale fundamental group is continuous. -/
lemma continuous_quadraticIntegralCharacter :
    Continuous (quadraticIntegralCharacter h2 hG x ℓ) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun m : Multiplicative (ZMod 2) =>
    Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℤ_[ℓ])).toMonoidHom
      (signHom m))).comp ((torsorCover G h2 hG).continuous_character x _)

/-- Rank one: conjugation is trivial, so the integral model of `ρ_G` is `ρ_G` itself. -/
lemma integralModel_quadraticCoverCharacter :
    haveI := compactSpace_etaleFundamentalGroup (Spec (.of A)) x
    integralModel (quadraticCoverCharacter h2 hG x ℓ)
      (continuous_quadraticCoverCharacter h2 hG x ℓ) = quadraticIntegralCharacter h2 hG x ℓ := by
  haveI := compactSpace_etaleFundamentalGroup (Spec (.of A)) x
  ext σ : 1
  apply Units.ext
  have hinj : Function.Injective (fun M : Matrix (Fin 1) (Fin 1) ℤ_[ℓ] =>
      M.map (PadicInt.Coe.ringHom (p := ℓ))) := fun M N h => by
    ext i j
    first
      | exact congrFun (congrFun h i) j
      | exact Subtype.val_injective (congrFun (congrFun h i) j)
      | exact congrArg Subtype.val (Subtype.val_injective (congrFun (congrFun h i) j))
      | exact congrArg _ (Subtype.val_injective (congrFun (congrFun h i) j))
  apply hinj
  have h1 := congrArg Units.val
    (map_integralModel (quadraticCoverCharacter h2 hG x ℓ)
      (continuous_quadraticCoverCharacter h2 hG x ℓ) σ)
  have h2' := congrArg Units.val (map_quadraticIntegralCharacter h2 hG x ℓ σ)
  set P := (exists_conj_integral (quadraticCoverCharacter h2 hG x ℓ)
    (continuous_quadraticCoverCharacter h2 hG x ℓ)).choose
  have hc : ∀ M N : Matrix (Fin 1) (Fin 1) ℚ_[ℓ], M * N = N * M := fun M N => by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  have h3 : (P⁻¹ * quadraticCoverCharacter h2 hG x ℓ σ * P : GL (Fin 1) ℚ_[ℓ]).val =
      (quadraticCoverCharacter h2 hG x ℓ σ).val := by
    rw [Units.val_mul, Units.val_mul, hc (P⁻¹).val, mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, mul_one]
  rw [h3] at h1
  exact h1.trans h2'.symm


end ChowlaDraft.QuadraticCover
