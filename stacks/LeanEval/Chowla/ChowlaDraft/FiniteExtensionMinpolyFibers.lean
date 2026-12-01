module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact minimal-polynomial fibers in finite field extensions. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Roots of a monic irreducible polynomial are exactly its minimal-polynomial fiber. -/
theorem mem_aroots_iff_minpoly_eq {P : F[X]} (hP : P.Monic) (hirr : Irreducible P) (x : K) :
    x ∈ P.aroots K ↔ minpoly F x = P := by
  rw [mem_aroots]
  constructor
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic hirr h.2 hP).symm
  · intro h
    exact ⟨hP.ne_zero,h ▸ minpoly.aeval F x⟩

/-- Minimal-polynomial fibers are represented by algebra embeddings of the root field. -/
def minpolyFiberEquivAlgHom {P : F[X]} (hP : P.Monic) (hirr : Irreducible P) :
    {x : K // minpoly F x = P} ≃ (AdjoinRoot P →ₐ[F] K) :=
  (Equiv.subtypeEquivRight (mem_aroots_iff_minpoly_eq (K := K) hP hirr)).symm.trans
    (AdjoinRoot.equiv K F P hP.ne_zero).symm

variable [Finite F] [Finite K]

/-- The minimal-polynomial fiber has degree-many elements exactly when that degree divides
that of the finite extension, and is empty otherwise. -/
theorem card_minpoly_fiber {P : F[X]} (hP : P.Monic) (hirr : Irreducible P) :
    Nat.card {x : K // minpoly F x = P} =
      if P.natDegree ∣ Module.finrank F K then P.natDegree else 0 := by
  let : Fact (Irreducible P) := ⟨hirr⟩
  let : Finite (AdjoinRoot P) :=
    Finite.of_equiv (Fin P.natDegree → F)
      (AdjoinRoot.powerBasisAux hP.ne_zero).equivFun.toEquiv.symm
  have hd : Module.finrank F (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hP.ne_zero).finrank
  rw [Nat.card_congr (minpolyFiberEquivAlgHom (K := K) hP hirr)]
  by_cases hdiv : P.natDegree ∣ Module.finrank F K
  · rw [ite_eq_left hdiv,Nat.card_eq_fintype_card]
    simpa only [hd] using FiniteField.card_algHom_of_finrank_dvd
      (F := F) (K := AdjoinRoot P) (L := K) (hd ▸ hdiv)
  · rw [ite_eq_right hdiv]
    have hn : ¬Nonempty (AdjoinRoot P →ₐ[F] K) := by
      rw [FiniteField.nonempty_algHom_iff_finrank_dvd,hd]
      exact hdiv
    let : IsEmpty (AdjoinRoot P →ₐ[F] K) := not_nonempty_iff.mp hn
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

omit [Finite F] in
/-- Nonempty minimal-polynomial fibers occur precisely at the dividing degrees. -/
theorem nonempty_minpoly_fiber_iff {P : F[X]} (hP : P.Monic) (hirr : Irreducible P) :
    Nonempty {x : K // minpoly F x = P} ↔ P.natDegree ∣ Module.finrank F K := by
  let : Fact (Irreducible P) := ⟨hirr⟩
  rw [←Equiv.nonempty_congr (minpolyFiberEquivAlgHom (K := K) hP hirr).symm,
    FiniteField.nonempty_algHom_iff_finrank_dvd]
  exact iff_of_eq (congrArg (fun d => d ∣ Module.finrank F K)
    (AdjoinRoot.powerBasis hP.ne_zero).finrank)

end
end ChowlaAndTwinPrimeOverFqT
