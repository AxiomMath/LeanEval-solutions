module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary: degree bound for a root over an adjoined element
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace KLOS.Descent

theorem finrank_adjoin_le_mul {K L : Type*} [Field K] [Field L] [Algebra K L] (η z : L)
    (hη : IsIntegral K η) (q : L[X]) (hq : q.Monic)
    (hz : aeval z q = 0) (hc : ∀ j, q.coeff j ∈ K⟮η⟯) :
    Module.finrank K K⟮z⟯ ≤ q.natDegree * Module.finrank K K⟮η⟯ := by
  classical
  set M : IntermediateField K L := K⟮η⟯ with hM
  haveI : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hη
  have hl : q ∈ Polynomial.lifts (algebraMap M L) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (mem_lifts q).1 hl
  have hinj : Function.Injective (algebraMap M L) := (algebraMap M L).injective
  have hq'm : q'.Monic := Polynomial.monic_of_injective hinj (hq' ▸ hq)
  have hdeg : q'.natDegree = q.natDegree := by
    rw [← hq']; exact (natDegree_map_eq_of_injective hinj q').symm
  have hz' : aeval z q' = 0 := by rw [← aeval_map_algebraMap L, hq']; exact hz
  have hzi : IsIntegral M z := ⟨q', hq'm, by rw [← aeval_def]; exact hz'⟩
  have h1 : Module.finrank M (IntermediateField.adjoin M {z}) ≤ q.natDegree := by
    rw [IntermediateField.adjoin.finrank hzi, ← hdeg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M z hq'm.ne_zero hz')
  set L1 := IntermediateField.adjoin M {z}
  haveI : FiniteDimensional M L1 := IntermediateField.adjoin.finiteDimensional hzi
  haveI : FiniteDimensional K L1 := FiniteDimensional.trans K M L1
  haveI : FiniteDimensional K (L1.restrictScalars K) := ‹FiniteDimensional K L1›
  have hle : K⟮z⟯ ≤ L1.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin M {z} rfl
  have h2 : Module.finrank K K⟮z⟯ ≤ Module.finrank K (L1.restrictScalars K) :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion hle).toLinearMap)
      (IntermediateField.inclusion_injective hle)
  have h3 : Module.finrank K (L1.restrictScalars K) = Module.finrank K M * Module.finrank M L1 :=
    by
    haveI : Module.Free M L1 := Module.Free.of_divisionRing M L1
    exact (Module.finrank_mul_finrank K M L1).symm
  have h4 : Module.finrank K (L1.restrictScalars K) = Module.finrank K L1 := rfl
  calc _ ≤ _ := h2
    _ = Module.finrank K M * Module.finrank M L1 := h3
    _ ≤ Module.finrank K M * q.natDegree := Nat.mul_le_mul_left _ h1
    _ = _ := mul_comm _ _

end KLOS.Descent

end
