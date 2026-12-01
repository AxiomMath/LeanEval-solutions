module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Node K2: the rank-one `ℓ`-adic representation of a product of Kummer characters

(BLUEPRINT-CS.md, node K2.) Given a topological group `Γ`, a finite field `k` (discrete),
finitely many continuous homomorphisms `φ i : Γ →* kˣ` and characters `χ i : kˣ →* ℚ_[ℓ]ˣ`,
`productRep φ χ : Γ →* GL (Fin 1) ℚ_[ℓ]` is `g ↦ (∏ i, χ i (φ i g))` viewed as a `1 × 1` matrix.
It is continuous, has trace/characteristic polynomial given by the product, and has finite image
(`(|k| - 1)`-torsion).
-/

@[expose] public section

open Polynomial

namespace DirichletWeylBound.CharSum

variable {Γ : Type*} [Group Γ] {k : Type*} [Field k] {ι : Type*} [Fintype ι] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The product character `Γ →* ℚ_[ℓ]ˣ`, `g ↦ ∏ i, χ i (φ i g)`. -/
noncomputable def productChar (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) : Γ →* ℚ_[ℓ]ˣ :=
  ∏ i, (χ i).comp (φ i)

theorem productChar_apply (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (g : Γ) :
    productChar φ χ g = ∏ i, χ i (φ i g) := by
  simp [productChar]

/-- The rank-one representation attached to a finite product of characters. -/
noncomputable def productRep (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) :
    Γ →* GL (Fin 1) ℚ_[ℓ] :=
  (Units.map (Matrix.scalar (Fin 1) : ℚ_[ℓ] →+* Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).toMonoidHom).comp
    (productChar φ χ)

theorem productRep_apply_val (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (g : Γ) :
    ((productRep φ χ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) =
      Matrix.scalar (Fin 1) (∏ i, (χ i (φ i g) : ℚ_[ℓ])) := by
  simp [productRep, productChar_apply, Units.coe_prod]

/-- Continuity of `productRep` (for the topology on `GL (Fin 1) ℚ_[ℓ]` used in the library). -/
theorem continuous_productRep [TopologicalSpace Γ] [TopologicalSpace k] [DiscreteTopology k]
    (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (hφ : ∀ i, Continuous (φ i)) :
    Continuous (productRep φ χ) := by
  have h : Continuous (fun g i => φ i g) := continuous_pi hφ
  have key : (productRep φ χ : Γ → GL (Fin 1) ℚ_[ℓ]) = (fun f : ι → kˣ =>
      (Units.map (Matrix.scalar (Fin 1) : ℚ_[ℓ] →+* Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).toMonoidHom)
        (∏ i, χ i (f i))) ∘ (fun g i => φ i g) := by
    ext1 g; simp [productRep, productChar_apply]
  rw [key]
  exact (continuous_of_discreteTopology).comp h

theorem trace_productRep (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (g : Γ) :
    Matrix.trace ((productRep φ χ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) =
      ∏ i, (χ i (φ i g) : ℚ_[ℓ]) := by
  simp [productRep_apply_val]

theorem productRep_pow_eq_one [Fintype k] (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (g : Γ) :
    productRep φ χ g ^ (Fintype.card k - 1) = 1 := by
  have hc : ∀ i, (χ i (φ i g)) ^ (Fintype.card k - 1) = 1 := by
    intro i
    rw [← map_pow]
    have : (φ i g) ^ (Fintype.card k - 1) = 1 := by
      classical
      rw [← Fintype.card_units]; exact pow_card_eq_one
    rw [this]; simp
  have : productChar φ χ g ^ (Fintype.card k - 1) = 1 := by
    rw [productChar_apply, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => hc i
  simp [productRep, ← map_pow, this]

theorem charpoly_productRep (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (g : Γ) :
    ((productRep φ χ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).charpoly =
      X - C (∏ i, (χ i (φ i g) : ℚ_[ℓ])) := by
  rw [productRep_apply_val]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]

end DirichletWeylBound.CharSum
