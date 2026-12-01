module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Stable

/-! # `H₁/H₂` is acceptable in `G/H₂` (NS12 Prop `accept`, step 2) -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm
open scoped commutatorElement

section Aux

variable {G : Type u} [Group G]

/-- iterated commutator subgroups, ambient version of the derived series -/
def commIter (B : Subgroup G) : ℕ → Subgroup G
  | 0 => B
  | k + 1 => ⁅commIter B k, commIter B k⁆

theorem commutator_self_le (B : Subgroup G) : ⁅B, B⁆ ≤ B :=
  Subgroup.commutator_le.mpr fun _ h1 _ h2 => B.mul_mem (B.mul_mem (B.mul_mem h1 h2) (B.inv_mem h1))
    (B.inv_mem h2)

theorem commIter_le (B : Subgroup G) (k : ℕ) : commIter B k ≤ B := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (commutator_self_le _).trans ih

theorem commIter_mono {B C : Subgroup G} (h : B ≤ C) (k : ℕ) : commIter B k ≤ commIter C k := by
  induction k with
  | zero => exact h
  | succ k ih => exact Subgroup.commutator_mono ih ih

theorem commIter_le_derivedSeries (B : Subgroup G) (k : ℕ) : commIter B k ≤ derivedSeries G k := by
  induction k with
  | zero => exact le_top
  | succ k ih => rw [derivedSeries_succ]; exact Subgroup.commutator_mono ih ih

theorem commutator_sup_le (X A : Subgroup G) [A.Normal] :
    ⁅X ⊔ A, X ⊔ A⁆ ≤ ⁅X, X⁆ ⊔ A := by
  have h1 : ⁅X ⊔ A, X ⊔ A⁆ ≤ ((⁅X ⊔ A, X ⊔ A⁆).map (QuotientGroup.mk' A)).comap
      (QuotientGroup.mk' A) := Subgroup.le_comap_map _ _
  refine h1.trans ?_
  have : A.map (QuotientGroup.mk' A) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨a, ha, rfl⟩; simpa using ha
  rw [Subgroup.map_commutator, Subgroup.map_sup, this, sup_bot_eq, ← Subgroup.map_commutator,
    Subgroup.comap_map_eq, QuotientGroup.ker_mk']

theorem eq_commIter_sup {A B : Subgroup G} [A.Normal] (hAB : A ≤ B) (h : ⁅B, B⁆ ⊔ A = B)
    (k : ℕ) : commIter B k ⊔ A = B := by
  induction k with
  | zero => exact sup_eq_left.mpr hAB
  | succ k ih =>
    refine le_antisymm (sup_le ((commIter_le B _)) hAB) ?_
    calc B = ⁅B, B⁆ ⊔ A := h.symm
      _ = ⁅commIter B k ⊔ A, commIter B k ⊔ A⁆ ⊔ A := by rw [ih]
      _ ≤ (⁅commIter B k, commIter B k⁆ ⊔ A) ⊔ A := sup_le_sup_right (commutator_sup_le _ _) _
      _ = commIter B (k + 1) ⊔ A := by rw [sup_assoc, sup_idem]; rfl

end Aux

theorem acceptable_H1_map {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal] :
    Acceptable ((H1 H).map (QuotientGroup.mk' (H2 H))) := by
  set f := QuotientGroup.mk' (H2 H) with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  set N := Nat.card G
  -- the bottom of the commutator iteration
  have hbot : commIter ((H1 H).map f) (N + 1) = ⊥ := by
    have hD : commIter ((H1 H).map f) N ≤ (solRes G).map f := by
      refine (commIter_le_derivedSeries _ N).trans ?_
      rw [← map_derivedSeries_eq hsurj]; rfl
    have hH : commIter ((H1 H).map f) N ≤ (H1 H).map f := commIter_le _ _
    rw [eq_bot_iff]
    refine Subgroup.commutator_le.mpr ?_
    intro p hp q hq
    obtain ⟨s, hs, rfl⟩ := hD hp
    obtain ⟨h, hh, rfl⟩ := hH hq
    have : ⁅s, h⁆ ∈ H2 H := by
      have h1 : ⁅h, s⁆ ∈ H2 H := Subgroup.commutator_mem_commutator hh hs
      rw [← commutatorElement_inv]; exact inv_mem h1
    rw [Subgroup.mem_bot, ← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).mpr this
  refine ⟨?_, ?_⟩
  · have := Subgroup.map_commutator (H1 H) ⊤ f
    rw [cIter_card_stable H, Subgroup.map_top, f.range_eq_top_of_surjective hsurj] at this
    exact this.symm
  · intro A B hA hB hBH hAB hmin hnc
    exfalso
    haveI := hA; haveI := hB
    have hM : ⁅B, B⁆ ⊔ A = B := by
      rcases hmin (⁅B, B⁆ ⊔ A) inferInstance le_sup_right (sup_le (commutator_self_le _) hAB.le)
        with h | h
      · exact absurd (h ▸ le_sup_left) hnc
      · exact h
    have := eq_commIter_sup hAB.le hM (N + 1)
    have hle : commIter B (N + 1) ≤ commIter ((H1 H).map f) (N + 1) := commIter_mono hBH _
    rw [hbot] at hle
    rw [le_bot_iff.mp hle, bot_sup_eq] at this
    exact absurd this hAB.ne

end NikolovSegal.RelComm.AcceptSeries
