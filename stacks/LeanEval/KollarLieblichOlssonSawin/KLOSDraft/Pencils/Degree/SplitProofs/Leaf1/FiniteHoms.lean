module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Finiteness of algebra maps to a residue field

Part of leaf 1 of the splitting argument. For a module-finite algebra `B` over `A` and a
maximal ideal `m` of `A`, there are only finitely many `A`-algebra maps `B → A/m`; the proof
passes to the finite-dimensional `A/m`-algebra `A/m ⊗[A] B`.

## Main results
* `KLOS.Split.L1.finite_algHom_quotient` : `B →ₐ[A] A ⧸ m` is finite for `B` module-finite over `A`.
-/

@[expose] public noncomputable section

namespace KLOS.Split.L1

open TensorProduct

theorem finite_algHom_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (m : Ideal A) [m.IsMaximal] : Finite (B →ₐ[A] (A ⧸ m)) := by
  let κ := A ⧸ m
  letI : Field κ := Ideal.Quotient.field m
  let T := κ ⊗[A] B
  have : Finite (T →ₐ[κ] κ) := inferInstance
  refine Finite.of_injective
    (fun φ : B →ₐ[A] κ => Algebra.TensorProduct.productLeftAlgHom (AlgHom.id κ κ) φ) ?_
  intro φ ψ h
  ext b
  have key : ∀ f : B →ₐ[A] κ,
      Algebra.TensorProduct.productLeftAlgHom (AlgHom.id κ κ) f ((1 : κ) ⊗ₜ[A] b) = f b := by
    intro f
    exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by simp)
  have := congrArg (fun f : T →ₐ[κ] κ => f ((1 : κ) ⊗ₜ[A] b)) h
  simp only [key] at this
  exact this

end KLOS.Split.L1

end
