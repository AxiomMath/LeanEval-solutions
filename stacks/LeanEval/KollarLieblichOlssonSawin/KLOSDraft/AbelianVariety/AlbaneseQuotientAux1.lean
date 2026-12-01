module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseAlgebra

set_option maxSynthPendingDepth 3

/-!
# Ring-level Galois criterion by the module rank (node AV-E1)

A finite group `G` acting faithfully on a domain `B`, finite and flat over an integrally closed
domain `R`, with `|G| = rank_R B`, is a Galois group of `B / R`.
-/

@[expose] public noncomputable section

open Module

namespace KLOS.AV

/-- If `|G| = finrank R B` then `R → B` is injective. -/
theorem algebraMap_injective_of_card_eq_finrank (G R B : Type*) [Group G] [Finite G]
    [CommRing R] [CommRing B] [Algebra R B] (h : Nat.card G = finrank R B) :
    Function.Injective (algebraMap R B) := by
  rw [← faithfulSMul_iff_algebraMap_injective]
  by_contra hf
  have := Module.finrank_eq_zero_of_not_faithfulSMul hf
  have hpos : 0 < Nat.card G := Nat.card_pos
  omega

attribute [local instance] FractionRing.liftAlgebra in
/-- Ring-level criterion with the rank phrased as `Module.finrank R B`. -/
theorem isGaloisGroup_of_card_eq_finrank_module (G R B : Type*) [Group G] [Finite G]
    [CommRing R] [CommRing B] [IsDomain R] [IsDomain B] [IsIntegrallyClosed R] [Algebra R B] [Algebra.IsIntegral R B]
    [MulSemiringAction G B] [FaithfulSMul G B] [SMulCommClass G R B]
    (h : Nat.card G = finrank R B) : IsGaloisGroup G R B := by
  have hinj : Function.Injective (algebraMap R B) :=
    algebraMap_injective_of_card_eq_finrank G R B h
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 hinj
  let K := FractionRing R
  let L := FractionRing B
  have : IsScalarTower R K L := inferInstance
  have : IsScalarTower R B L := inferInstance
  let _ : MulSemiringAction G L := IsFractionRing.mulSemiringAction G B L
  have hK : finrank K L = finrank R B := IsFractionRing.finrank_eq R K B L
  have : Module.Finite K L := Module.finite_of_finrank_pos (by
    rw [hK, ← h]; exact Nat.card_pos)
  exact isGaloisGroup_of_card_eq_finrank_fractionRing G R B K L (h.trans hK.symm)

end KLOS.AV

end
