module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteAlgebraNorm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Tensor norm and base change

The norm of a tensor algebra commutes with change of the left coefficient algebra, and tensoring with a finite product distributes over the components.
-/

namespace ChowlaAndTwinPrimeOverFqT
open scoped TensorProduct
noncomputable section

/-- The norm of a tensor algebra commutes with changing its left coefficient algebra. -/
theorem norm_tensor_map_left (F A K E : Type*) [CommRing F] [CommRing A]
    [CommRing K] [CommRing E] [Algebra F A] [Algebra F K] [Algebra A K]
    [IsScalarTower F A K] [Algebra F E] [Module.Finite F E] [Module.Free F E]
    (b : A ⊗[F] E) :
    Algebra.norm K (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F A K)
      (AlgHom.id F E) b) = algebraMap A K (Algebra.norm A b) := by
  let e := Algebra.TensorProduct.cancelBaseChange F A K K E
  have he : e (1 ⊗ₜ[A] b) = Algebra.TensorProduct.map (IsScalarTower.toAlgHom F A K)
      (AlgHom.id F E) b := by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [e, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  rw [← he, Algebra.norm_eq_of_algEquiv, norm_baseChange]

/-- Tensoring a finite product on the left distributes into its actual component tensor algebras. -/
def tensorPiLeftEquiv (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)] :
    (∀ i, A i) ⊗[F] E ≃ₐ[F] (∀ i, A i ⊗[F] E) :=
  (Algebra.TensorProduct.comm F (∀ i, A i) E).trans
    ((Algebra.TensorProduct.piRight F F E A).trans
      (AlgEquiv.piCongrRight (fun i => Algebra.TensorProduct.comm F E (A i))))

/-- `tensorPiLeftEquiv` sends a pure tensor `a ⊗ x` to the tuple of pure tensors `a i ⊗ x`. -/
@[simp] theorem tensorPiLeftEquiv_tmul (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)] (a : ∀ i, A i) (x : E) (i : ι) :
    tensorPiLeftEquiv F E A (a ⊗ₜ[F] x) i = a i ⊗ₜ[F] x := by
  simp [tensorPiLeftEquiv]

end
end ChowlaAndTwinPrimeOverFqT
