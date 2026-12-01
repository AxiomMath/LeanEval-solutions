module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.NormCharacterPullback
public import LeanEval.Chowla.ChowlaDraft.NormLinearTensor
public import LeanEval.Chowla.ChowlaDraft.SquarefreeSplitTensor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Product-field characters for squarefree norms

A split separable (in particular squarefree) modulus produces a product-field character realizing its norm sums, preserving the full root-exclusion set.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped TensorProduct
noncomputable section

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
variable {T : Type*} [CommMonoidWithZero T]

/-- A split separable modulus produces an actual product-field character realizing its norm sums. -/
theorem exists_separable_norm_product_character (P : F[X]) (hP : P.Monic)
    (hsep : P.Separable) (hsplit : (P.map (algebraMap F E)).Splits)
    (χ : MulChar (AdjoinRoot P) T) :
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧
      ∃ η : MulChar (Fin P.natDegree → E) T,
        ∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
          η (fun i => α i - x) := by
  obtain ⟨α, hα, _hfact, e, heroot, heconst⟩ := exists_split_adjoinRoot_tensor F E P hP hsep hsplit
  let A := AdjoinRoot P
  let B := A ⊗[F] E
  let c := Algebra.TensorProduct.comm F A E
  let e' : B ≃* (Fin P.natDegree → E) := c.toMulEquiv.trans e.toMulEquiv
  let ν := mulCharNormPullback A B χ
  let η := mulCharDomainEquiv e' ν
  refine ⟨α, hα, η, ?_⟩
  intro x
  let y : B := algebraMap A B (AdjoinRoot.root P) - 1 ⊗ₜ[F] x
  have he : e' y = fun i => α i - x := by
    change e (c y) = _
    dsimp only [y]
    rw [map_sub, map_sub]
    change e (1 ⊗ₜ[F] AdjoinRoot.root P) - e (x ⊗ₜ[F] (1 : A)) = _
    rw [heroot, heconst]
    rfl
  rw [normLinearPolynomial_mk_tensor F E]
  change ν y = η (fun i => α i - x)
  rw [← he]
  exact (mulCharDomainEquiv_apply_image e' ν y).symm

/-- The product-field character preserves the full root-exclusion set, including inactive factors. -/
theorem mulChar_linear_coordinates_ne_zero_iff [Nontrivial T]
    {ι : Type*} (α : ι → E) (η : MulChar (ι → E) T) (x : E) :
    η (fun i => α i - x) ≠ 0 ↔ ∀ i, x ≠ α i := by
  rw [MulChar.apply_ne_zero_iff, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, sub_ne_zero, ne_comm]

/-- Squarefree finite-field moduli give the actual norm character and its exact support. -/
theorem exists_squarefree_norm_product_character [Finite F] [Nontrivial T]
    (P : F[X]) (hP : P.Monic) (hsq : Squarefree P)
    (hsplit : (P.map (algebraMap F E)).Splits) (χ : MulChar (AdjoinRoot P) T) :
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧
      ∃ η : MulChar (Fin P.natDegree → E) T,
        (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
          η (fun i => α i - x)) ∧
        (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) ≠ 0 ↔
          ∀ i, x ≠ α i) := by
  obtain ⟨α, hα, η, hη⟩ := exists_separable_norm_product_character F E P hP
    (PerfectField.separable_iff_squarefree.mpr hsq) hsplit χ
  refine ⟨α, hα, η, hη, ?_⟩
  intro x
  rw [hη]
  exact mulChar_linear_coordinates_ne_zero_iff E α η x

end
end ChowlaAndTwinPrimeOverFqT
