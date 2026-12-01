module

public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Artinian.Module

set_option maxSynthPendingDepth 3

/-!
# Dimension of a finite local `k`-algebra via its length
-/

@[expose] public noncomputable section

open Module

namespace KLOS.CoreProof

variable {k : Type*} [Field k]

/-- Invariance of length under a ring isomorphism. -/
theorem length_self_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  letI : Algebra S R := e.symm.toRingHom.toAlgebra
  have h1 : Module.length S R = Module.length R R :=
    Module.length_eq_of_surjective (S := S) (R := R) (M := R) e.symm.surjective
  rw [← h1]
  exact LinearEquiv.length_eq
    { toFun := e, map_add' := e.map_add, invFun := e.symm, left_inv := e.symm_apply_apply,
      right_inv := e.apply_symm_apply,
      map_smul' := fun s r => by
        change e (e.symm s * r) = s * e r
        simp }

theorem finrank_eq_length_mul_finrank_residueField (C : Type*) [CommRing C] [IsLocalRing C]
    [Algebra k C] [Module.Finite k C] :
    Module.finrank k C = (Module.length C C).toNat *
      Module.finrank k (IsLocalRing.ResidueField C) := by
  haveI : Nontrivial C := inferInstance
  haveI : IsLocalHom (algebraMap k C) := by
    refine ⟨fun a ha => ?_⟩
    have : a ≠ 0 := by
      rintro rfl
      simp at ha
    exact isUnit_iff_ne_zero.mpr this
  have h := IsLocalRing.length_restrictScalars k C C
  haveI : Module.Finite k (IsLocalRing.ResidueField C) :=
    Module.Finite.of_surjective (Algebra.linearMap C _ |>.restrictScalars k) 
      (IsLocalRing.residue_surjective)
  have h1 : Module.length k C = (Module.finrank k C : ℕ∞) := Module.length_eq_finrank k C
  have h2 : Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField C) =
      (Module.finrank k (IsLocalRing.ResidueField C) : ℕ∞) := by
    rw [← Module.length_eq_of_surjective (S := k) (R := IsLocalRing.ResidueField k)
      IsLocalRing.residue_surjective]
    exact Module.length_eq_finrank k _
  rw [h1, h2] at h
  have := congrArg ENat.toNat h
  simpa [ENat.toNat_mul] using this

end KLOS.CoreProof

end
