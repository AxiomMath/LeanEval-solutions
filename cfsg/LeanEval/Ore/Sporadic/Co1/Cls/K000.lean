module

public import LeanEval.Ore.Sporadic.Co1.Assembly

public section

namespace CFSG.LeanEval.Ore.Co1S.C000

open CFSG.Sporadic.Co1Schreier

@[expose] def r : Ex := Ex.w []
@[expose] def cd : CertData := { r := r, n := 1, c := 4157776806543360000, sig := [] }

theorem rg : r.g = 1 := Subtype.ext rfl

theorem cert : ClassCert cd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show r.g ∈ commutatorSet ↥GA
    rw [rg]
    exact ⟨1, 1, by simp⟩
  · show Nat.card ↥(Subgroup.centralizer ({r.g} : Set ↥GA)) ≤ 4157776806543360000
    rw [← card_GA_eq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · show orderOf r.g = 1
    rw [rg]; exact orderOf_one
  · intro p hp
    simp [cd] at hp

end CFSG.LeanEval.Ore.Co1S.C000
