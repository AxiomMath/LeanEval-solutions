module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Set-up lemmas: `k(u)` as the fraction field of `k[X]`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.NicePencil.IsPairProof.AlgCore

variable {k M : Type*} [Field k] [Field M] [Algebra k M]

/-- `k[X]` acts on `k(u)` through `X ↦ u`. -/
@[reducible] def adjoinAlgebra (u : M) : Algebra k[X] (IntermediateField.adjoin k {u}) :=
  (aeval (⟨u, IntermediateField.mem_adjoin_simple_self k u⟩ :
    IntermediateField.adjoin k {u})).toRingHom.toAlgebra

theorem algebraMap_adjoin_coe (u : M) (p : k[X]) :
    ((letI := adjoinAlgebra (k := k) u; algebraMap k[X] (IntermediateField.adjoin k {u}) p : _) :
      M) = aeval u p := by
  letI := adjoinAlgebra (k := k) u
  have := Polynomial.aeval_algHom_apply (IntermediateField.adjoin k {u}).val
    (⟨u, IntermediateField.mem_adjoin_simple_self k u⟩ : IntermediateField.adjoin k {u}) p
  simpa [adjoinAlgebra, RingHom.algebraMap_toAlgebra, eq_comm] using this

theorem isFractionRing_adjoin (u : M) (hinj : Function.Injective (aeval u : k[X] →ₐ[k] M)) :
    letI := adjoinAlgebra (k := k) u
    IsFractionRing k[X] (IntermediateField.adjoin k {u}) := by
  letI := adjoinAlgebra (k := k) u
  have hinj' : Function.Injective (algebraMap k[X] (IntermediateField.adjoin k {u})) := by
    intro p q h
    apply hinj
    rw [← algebraMap_adjoin_coe, ← algebraMap_adjoin_coe (k := k) u q]
    exact congrArg Subtype.val h
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨y, hy⟩
    refine IsUnit.mk0 _ (fun h => ?_)
    exact nonZeroDivisors.ne_zero hy (hinj' (by simpa using h))
  · intro z
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (α := u) k (z : M)).1 z.2
    by_cases hs : s = 0
    · refine ⟨(0, 1), ?_⟩
      apply Subtype.ext
      simp [hrs, hs]
    · refine ⟨(r, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), ?_⟩
      apply Subtype.ext
      have hs' : aeval u s ≠ 0 := fun h => hs (hinj (by simpa using h))
      simp only [Subtype.coe_mk, MulMemClass.coe_mul]
      rw [algebraMap_adjoin_coe, algebraMap_adjoin_coe, hrs]
      field_simp
  · intro x y h
    exact ⟨1, by rw [hinj' h]⟩

end KLOS.NicePencil.IsPairProof.AlgCore

end
