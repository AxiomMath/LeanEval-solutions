module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtStub

/-!
# ²E₆ item I3(C): numerics `hAk` of the edge instances E10 and E01
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- `hAk` of the edge `j = 0`, `k = 1`, `S = {2, 3}`, `β = 1`. -/
theorem e6t_hAk_10 (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    1 + 2 + ∑ i ∈ ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin (Tag.rank .F4))).erase ⟨1, by decide⟩,
      (e6tCore hθ (badE6 θ)).bad ⟨1, by decide⟩ i ≤ Nat.card (Apar θ ⟨1, by decide⟩) := by
  have hb : (e6tCore hθ (badE6 θ)).bad = badE6 θ := rfl
  have herase : ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin (Tag.rank .F4))).erase ⟨1, by decide⟩ =
      {⟨2, by decide⟩, ⟨3, by decide⟩} := by
    apply Finset.erase_eq_of_notMem
    simp [Fin.ext_iff]
  rw [herase, hb, Finset.sum_pair (by simp [Fin.ext_iff])]
  have h2 : badE6 θ (⟨1, by decide⟩ : Fin (Tag.rank .F4)) ⟨2, by decide⟩ = Nat.card (fixedFieldE6 θ) + 1 := by
    simp [badE6]
  have h3 : badE6 θ (⟨1, by decide⟩ : Fin (Tag.rank .F4)) ⟨3, by decide⟩ = 0 := by
    simp [badE6]
  rw [h2, h3]
  change _ ≤ Nat.card k
  rw [hcard]
  nlinarith

/-- `hAk` of the edge `j = 1`, `k = 0`... trivial form: `S = ∅` (E01). -/
theorem e6t_hAk_01 (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    1 + 2 + ∑ i ∈ (∅ : Finset (Fin (Tag.rank .F4))).erase ⟨0, by decide⟩,
      (e6tCore hθ (badE6 θ)).bad ⟨0, by decide⟩ i ≤ Nat.card (Apar θ ⟨0, by decide⟩) := by
  simp only [Finset.erase_empty, Finset.sum_empty, add_zero]
  change _ ≤ Nat.card k
  rw [hcard]
  nlinarith

end CFSG.LeanEval.Ore.TwistedE6Core
