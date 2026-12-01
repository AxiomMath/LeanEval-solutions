module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Unramified.Field

set_option maxSynthPendingDepth 3

/-!
# Algebra for `RDG.fibre_weighted_card`: the fibre of a finite étale algebra over a maximal ideal
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Lift6410.RDG

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A) [m.IsMaximal]

theorem fibre_etale [Algebra.Etale A B] :
    Algebra.Etale (A ⧸ m) (B ⧸ m.map (algebraMap A B)) := by
  have h : Algebra.Etale (A ⧸ m) ((A ⧸ m) ⊗[A] B) := Algebra.Etale.baseChange A B (A ⧸ m)
  exact Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B m).symm

theorem fibre_isReduced [Algebra.Etale A B] : IsReduced (B ⧸ m.map (algebraMap A B)) := by
  haveI := fibre_etale (A := A) (B := B) m
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  exact Algebra.FormallyUnramified.isReduced_of_field (A ⧸ m) (B ⧸ m.map (algebraMap A B))

theorem fibre_finite [Module.Finite A B] : Module.Finite (A ⧸ m) (B ⧸ m.map (algebraMap A B)) :=
  Module.Finite.of_restrictScalars_finite A (A ⧸ m) (B ⧸ m.map (algebraMap A B))

theorem fibre_finrank [IsDomain A] [Module.Finite A B] [Module.Flat A B] :
    Module.finrank (A ⧸ m) (B ⧸ m.map (algebraMap A B)) = Module.finrank A B := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have h1 := Ideal.finrank_fiber_eq_finrank (M := B) m
  rw [← h1]
  rw [(Algebra.TensorProduct.quotIdealMapEquivQuotTensor B m).toLinearEquiv.finrank_eq]
  have e := (AlgebraTensorModule.cancelBaseChange A (A ⧸ m) m.ResidueField m.ResidueField B)
  rw [← e.finrank_eq, Module.finrank_baseChange (S := A ⧸ m) (R := m.ResidueField)]

end KLOS.Lift6410.RDG

end
