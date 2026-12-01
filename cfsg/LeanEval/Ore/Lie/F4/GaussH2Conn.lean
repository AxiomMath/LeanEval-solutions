module

public import LeanEval.Ore.Lie.F4.GaussH2Defs

/-!
# H2′ W5: connectedness of the Dynkin diagram, and `α_k+α_j` is a root iff the Cartan entry ≠ 0.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

/-- Literal-rank formulation with plain functions, so that `decide` finds the instances. -/
abbrev NegOneQ (n : ℕ) (M : Fin n → Fin n → ℤ) : Prop :=
  ∀ k j : Fin n, k ≠ j → M k j ≠ 0 → M k j = -1 ∨ M j k = -1

/-- A matrix `M` on `Fin n` is connected: every proper non-empty subset `S` has an index `k ∈ S` and `j ∉ S` with `M k j ≠ 0`. -/
abbrev ConnQ (n : ℕ) (M : Fin n → Fin n → ℤ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ k ∈ S, ∃ j ∉ S, k ≠ j ∧ M k j ≠ 0

/-- The Cartan matrix of type `G2`. -/
abbrev cG2 : Fin 2 → Fin 2 → ℤ := Tag.G2.cartan
/-- The Cartan matrix of type `F4`. -/
abbrev cF4 : Fin 4 → Fin 4 → ℤ := Tag.F4.cartan
/-- The Cartan matrix of type `D4`. -/
abbrev cD4 : Fin 4 → Fin 4 → ℤ := Tag.D4.cartan
/-- The Cartan matrix of type `E6`. -/
abbrev cE6 : Fin 6 → Fin 6 → ℤ := Tag.E6.cartan
/-- The Cartan matrix of type `E7`. -/
abbrev cE7 : Fin 7 → Fin 7 → ℤ := Tag.E7.cartan
/-- The Cartan matrix of type `E8`. -/
abbrev cE8 : Fin 8 → Fin 8 → ℤ := Tag.E8.cartan

set_option maxRecDepth 100000 in
theorem negOneQ (τ : Tag) : NegOneQ τ.rank τ.cartan := by
  cases τ
  · exact (by decide : NegOneQ 2 cG2)
  · exact (by decide : NegOneQ 4 cF4)
  · exact (by decide : NegOneQ 4 cD4)
  · exact (by decide : NegOneQ 6 cE6)
  · exact (by decide : NegOneQ 7 cE7)
  · exact (by decide : NegOneQ 8 cE8)

set_option maxRecDepth 100000 in
theorem connQ (τ : Tag) : ConnQ τ.rank τ.cartan := by
  cases τ
  · exact (by decide : ConnQ 2 cG2)
  · exact (by decide : ConnQ 4 cF4)
  · exact (by decide : ConnQ 4 cD4)
  · exact (by decide : ConnQ 6 cE6)
  · exact (by decide : ConnQ 7 cE7)
  · exact (by decide : ConnQ 8 cE8)

theorem cartan_neg_one (τ : Tag) {k j : Fin τ.rank} (hkj : k ≠ j) (h : τ.cartan k j ≠ 0) :
    τ.cartan k j = -1 ∨ τ.cartan j k = -1 :=
  negOneQ τ k j hkj h

private theorem reflect_single (τ : Tag) (k j : Fin τ.rank) (hkj : k ≠ j) :
    reflect τ k (Pi.single j 1) = Pi.single j 1 - τ.cartan k j • Pi.single k 1 := by
  unfold reflect
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

private theorem adj_of_neg_one {τ : Tag} {k j : Fin τ.rank} (hkj : k ≠ j) (h : τ.cartan k j = -1) :
    AdjRoot τ k j := by
  have := IsRoot.reflect (τ := τ) k (IsRoot.basis j)
  rw [reflect_single τ k j hkj, h] at this
  unfold AdjRoot
  convert this using 1
  simp [add_comm]

theorem adjRoot_of_cartan_ne {τ : Tag} {k j : Fin τ.rank} (hkj : k ≠ j) (h : τ.cartan k j ≠ 0) :
    AdjRoot τ k j := by
  rcases cartan_neg_one τ hkj h with h1 | h1
  · exact adj_of_neg_one hkj h1
  · exact adjRoot_comm (adj_of_neg_one hkj.symm h1)

/-- Per-tag finite check (`decide` on the explicit Cartan matrices). -/
theorem dynkin_connected (τ : Tag) (S : Finset (Fin τ.rank)) (hne : S.Nonempty)
    (hS : S ≠ Finset.univ) : ∃ k ∈ S, ∃ j ∉ S, k ≠ j ∧ τ.cartan k j ≠ 0 := by
  exact connQ τ S hne hS

end CFSG.LeanEval.Ore.Chev
