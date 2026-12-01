module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumIntermediate
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumTrivial
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryScalarSupport

open Complex PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- A full residue-scaling character law forces primitive-row support at prime-square level. -/
theorem prime_square (K : ZMod (p^2) → ZMod (p^2) → ℂ)
    (ψ : DirichletCharacter ℂ (p^2))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (c d : ZMod (p^2)) (hc : ¬ IsUnit c) (hd : ¬ IsUnit d) : K c d = 0 := by
  have hr (z : ZMod (p^2)) (hz : ¬ IsUnit z) : reduction p z = 0 := by
    by_contra h
    exact hz ((CompleteCharacterSumTrivial.primePower_isUnit_iff
      (Fact.out : p.Prime) (by decide : 0 < 2) z).mpr h)
  obtain ⟨a, rfl⟩ := CompleteCharacterSumIntermediate.exists_increment c (hr c hc)
  obtain ⟨b, rfl⟩ := CompleteCharacterSumIntermediate.exists_increment d (hr d hd)
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  rw [principalIncrement_intCast, principalIncrement_intCast, hS]
  have hp : ¬ IsUnit (p : ZMod (p^2)) := by
    intro h
    have hn := (CompleteCharacterSumTrivial.primePower_isUnit_iff
      (Fact.out : p.Prime) (by decide : 0 < 2) (p : ZMod (p^2))).mp h
    exact hn (by simp)
  rw [ψ.map_nonunit hp, zero_mul]

end DirichletWeylBound.BoundaryScalarSupport
