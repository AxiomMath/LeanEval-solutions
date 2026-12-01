module

public import CFSG.Models
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LieOut.Classical
import Mathlib
import CFSG.Adapters.TauCetiLieModels

/-!
# `|Out|` of Lie-type carriers over fields of bounded order (node `qs-lie-out`)

Classical families (unbounded rank): the per-family bounds of `LieOut.Classical`, transported along
the corpus model equivalences `CFSG.Models.lieModel_*`.  Exceptional families: for bounded field
order there are only finitely many indices, so any bound works.
-/

public section

namespace NikolovSegal.Quasisimple.LieOut

open TauCeti CFSG.Assembly.LowTwoRank

/-- The classical (unbounded-rank) constructors. -/
@[expose] def IsClassicalIdx : LieTypeIndex → Prop
  | .A _ _ | .twistedA _ _ | .B _ _ | .C _ _ | .D _ _ | .twistedD _ _ => True
  | _ => False

theorem classical_of_lieModel {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ} (hn : n ≠ 0)
    (h : CFSG.Models.LieModel G t n p f) : StatedClassicalModel G t n p f := by
  rcases h.2 with h2 | ⟨h0, -⟩
  · exact h2
  · exact absurd h0 hn

theorem classical_bound (K : ℕ) (d : ValidLieTypeIndex) (hd : d.fieldOrder ≤ K)
    (hc : IsClassicalIdx d.1) :
    (MulAut.conj (G := d.Group)).range.index ≤ 24 * K * K + 24 * K + 1 := by
  have hK : d.characteristic ^ d.fieldExponent ≤ K :=
    (ValidLieTypeIndex.fieldOrder_eq_characteristic_pow d) ▸ hd
  obtain ⟨idx, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  cases idx with
  | A r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have h := classical_of_lieModel (by omega) (CFSG.Models.lieModel_A r q hv (MulEquiv.refl _))
    rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
    · have := psl_two h hd
      nlinarith
    · have := psl_high (by omega) h hd
      nlinarith
  | twistedA r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have h := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedA r q hv (MulEquiv.refl _))
    have := psu h hK
    nlinarith
  | B r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    rcases CFSG.Models.lieModel_B r q hv (MulEquiv.refl _) with h | h
    · have := psp (classical_of_lieModel (by omega) h) hd
      nlinarith
    · have := pOmegaOdd (classical_of_lieModel (by omega) h) hd
      nlinarith
  | C r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have := psp (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_C r q hv (MulEquiv.refl _))) hd
    nlinarith
  | D r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have := pOmegaPlus (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_D r q hv (MulEquiv.refl _))) hd
    nlinarith
  | twistedD r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A,
      LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C,
      LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have := pOmegaMinus (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _))) hd
    nlinarith
  | _ => exact hc.elim


theorem finite_primePower (K : ℕ) : {q : PrimePower | q.card ≤ K}.Finite := by
  have hinj : Set.InjOn (fun q : PrimePower => (q.p, q.exponent)) Set.univ := by
    rintro a - b - h
    simp only [Prod.mk.injEq] at h
    exact PrimePower.ext h.1 h.2
  refine ((Set.finite_Iic K).prod (Set.finite_Iic K)).preimage (hinj.mono (Set.subset_univ _))
    |>.subset ?_
  intro q hq
  have hq : q.p ^ q.exponent ≤ K := by simpa using hq
  have h1 : q.p ≤ K := (Nat.le_self_pow q.exponent_pos.ne' _).trans hq
  have h2 : q.exponent ≤ K := (Nat.lt_pow_self q.prime_p.one_lt).le.trans hq
  exact ⟨h1, h2⟩

/-- Indices of the non-classical families over fields of order `≤ K`: a finite set. -/
def exceptionalIdx (K : ℕ) : Set LieTypeIndex :=
  (LieTypeIndex.E6 '' {q | q.card ≤ K}) ∪ (LieTypeIndex.E7 '' {q | q.card ≤ K}) ∪
  (LieTypeIndex.E8 '' {q | q.card ≤ K}) ∪ (LieTypeIndex.F4 '' {q | q.card ≤ K}) ∪
  (LieTypeIndex.G2 '' {q | q.card ≤ K}) ∪ (LieTypeIndex.twistedE6 '' {q | q.card ≤ K}) ∪
  (LieTypeIndex.trialityD4 '' {q | q.card ≤ K}) ∪
  (LieTypeIndex.suzuki '' {m | m ≤ K}) ∪ (LieTypeIndex.reeG2 '' {m | m ≤ K}) ∪
  (LieTypeIndex.reeF4 '' {m | m ≤ K}) ∪ {LieTypeIndex.tits}

theorem finite_exceptionalIdx (K : ℕ) : (exceptionalIdx K).Finite := by
  have h := finite_primePower K
  have hm : {m : ℕ | m ≤ K}.Finite := Set.finite_Iic K
  unfold exceptionalIdx
  refine ((((((((((h.image _).union (h.image _)).union (h.image _)).union (h.image _)).union
    (h.image _)).union (h.image _)).union (h.image _)).union (hm.image _)).union
    (hm.image _)).union (hm.image _)).union (Set.finite_singleton _)

theorem mem_exceptionalIdx {K : ℕ} (d : ValidLieTypeIndex) (hd : d.fieldOrder ≤ K)
    (hc : ¬ IsClassicalIdx d.1) : d.1 ∈ exceptionalIdx K := by
  obtain ⟨idx, hv⟩ := d
  simp only [ValidLieTypeIndex.fieldOrder] at hd
  cases idx <;> simp only [IsClassicalIdx, not_true_eq_false] at hc <;>
    simp only [exceptionalIdx, Set.mem_union, Set.mem_image, Set.mem_setOf_eq,
      Set.mem_singleton_iff, LieTypeIndex.fieldOrder_E6, LieTypeIndex.fieldOrder_E7,
      LieTypeIndex.fieldOrder_E8, LieTypeIndex.fieldOrder_F4, LieTypeIndex.fieldOrder_G2,
      LieTypeIndex.fieldOrder_twistedE6, LieTypeIndex.fieldOrder_trialityD4,
      LieTypeIndex.fieldOrder_suzuki, LieTypeIndex.fieldOrder_reeG2,
      LieTypeIndex.fieldOrder_reeF4] at hd ⊢
  all_goals (try simp [hd])
  all_goals first
    | simpa using hd
    | exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hd)
    | exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hd)


theorem lie_outer_index_le_main (K : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ d : ValidLieTypeIndex,
    d.fieldOrder ≤ K → (MulAut.conj (G := d.Group)).range.index ≤ N := by
  have hfin : {d : ValidLieTypeIndex | d.1 ∈ exceptionalIdx K}.Finite :=
    (finite_exceptionalIdx K).preimage (Subtype.val_injective.injOn)
  obtain ⟨N0, hN0⟩ := (hfin.image
    (fun d : ValidLieTypeIndex => (MulAut.conj (G := d.Group)).range.index)).bddAbove
  refine ⟨N0 + (24 * K * K + 24 * K + 1), by omega, fun d hd => ?_⟩
  by_cases hc : IsClassicalIdx d.1
  · have := classical_bound K d hd hc
    omega
  · have : (MulAut.conj (G := d.Group)).range.index ≤ N0 := hN0 ⟨d, mem_exceptionalIdx d hd hc, rfl⟩
    omega

end NikolovSegal.Quasisimple.LieOut
