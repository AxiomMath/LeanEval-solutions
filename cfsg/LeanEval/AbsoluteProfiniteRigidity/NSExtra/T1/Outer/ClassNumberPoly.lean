module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Groups
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.OrderBound
public import CFSG.Adapters.TauCetiLieModels

/-!
# `LieClassNumberPoly`

`k(d.Group) ≤ q^(648 (r+1))`: classical families through the matrix-group bound
`ClassNum.card_conjClasses_statedClassical_le`, bounded-rank families through `|G| ≤ q^(8 (r+1)²)`.

Blueprint node: `KP` (`lieClassNumberPoly`) in `BLUEPRINT.md`; the class number bounds of
`BLUEPRINT-ClassNumber.md`.
Main result: `lieClassNumberPoly`, the polynomial class number bound for groups of Lie type.
References: Liebeck–Shalev, Fulman–Guralnick (class numbers of finite groups of Lie type);
Kleidman–Liebeck (subgroup structure of classical groups); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open CFSG.Open CFSG.Models TauCeti
open NikolovSegal.T1 (untwistedRank)

/-- Class number of a classical Lie model in terms of `q = p^f` and the rank bound `n ≤ r + 1`. -/
theorem card_conjClasses_le_of_lieModel {G : Type} [Group G] {t : StatedLieTag} {n p f r : ℕ}
    (hm : LieModel G t n p f) (hn : 0 < n) (hnr : n ≤ r + 1) :
    Nat.card (ConjClasses G) ≤ (p ^ f) ^ (648 * (r + 1)) := by
  rcases hm with ⟨hadm, h | ⟨rfl, _⟩⟩
  · have hp : 2 ≤ p := hadm.1.two_le
    refine (ClassNum.card_conjClasses_statedClassical_le h).trans ?_
    refine Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun h0 => ?_) ?_
    · rw [pow_eq_zero_iff'] at h0
      omega
    · nlinarith
  · exact absurd hn (lt_irrefl 0)

/-- The number of conjugacy classes of a finite group is at most its order. -/
theorem card_conjClasses_le_card (G : Type*) [Group G] [Finite G] :
    Nat.card (ConjClasses G) ≤ Nat.card G :=
  Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective

/-- Transport through an isomorphism and a model. -/
theorem card_conjClasses_le_of_model (d : ValidLieTypeIndex) {t : StatedLieTag} {n p f : ℕ}
    (hm : LieModel d.Group t n p f) (hn : 0 < n) (hnr : n ≤ untwistedRank d.1 + 1)
    (hq : p ^ f = d.fieldOrder) :
    Nat.card (ConjClasses d.Group) ≤ 1 * d.fieldOrder ^ (648 * (untwistedRank d.1 + 1)) := by
  rw [one_mul, ← hq]
  exact card_conjClasses_le_of_lieModel hm hn hnr

/-- **Class numbers of groups of Lie type are polynomial in `q^(r+1)`.** -/
theorem lieClassNumberPoly : LieClassNumberPoly := by
  refine ⟨1, 648, fun d => ?_⟩
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨d, hv⟩ ≃* ValidLieTypeIndex.Group ⟨d, hv⟩ := MulEquiv.refl _
  have hq0 := LieTypeIndex.fieldOrder_eq_characteristic_pow d
  have hbd : ∀ (hd : ValidLieTypeIndex.rank ⟨d, hv⟩ ≤ 8),
      Nat.card (ConjClasses (ValidLieTypeIndex.Group ⟨d, hv⟩)) ≤
        1 * (ValidLieTypeIndex.fieldOrder ⟨d, hv⟩) ^ (648 * (untwistedRank d + 1)) := by
    intro hd
    haveI := (CFSG.Assembly.index_finite_simple (.lie ⟨d, hv⟩)).1
    refine (card_conjClasses_le_card _).trans ?_
    refine (card_group_le_fieldOrder_pow ⟨d, hv⟩).trans ?_
    rw [one_mul]
    refine Nat.pow_le_pow_right (ValidLieTypeIndex.fieldOrder_pos ⟨d, hv⟩) ?_
    have : (ValidLieTypeIndex.rank ⟨d, hv⟩ + 1) ^ 2 ≤ 81 := by nlinarith
    nlinarith
  cases d with
  | A r q =>
    exact card_conjClasses_le_of_model _ (lieModel_A r q hv e) (by simp at hr; omega)
      (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
  | twistedA r q =>
    exact card_conjClasses_le_of_model _ (lieModel_twistedA r q hv e) (by simp at hr; omega)
      (by simp [untwistedRank]) (ValidLieTypeIndex.fieldOrder_eq_characteristic_pow ⟨_, hv⟩).symm
  | B r q =>
    rcases lieModel_B r q hv e with h | h
    · exact card_conjClasses_le_of_model _ h (by simp at hr; omega)
        (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
    · exact card_conjClasses_le_of_model _ h (by simp at hr; omega)
        (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
  | C r q =>
    exact card_conjClasses_le_of_model _ (lieModel_C r q hv e) (by simp at hr; omega)
      (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
  | D r q =>
    exact card_conjClasses_le_of_model _ (lieModel_D r q hv e) (by simp at hr; omega)
      (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
  | twistedD r q =>
    exact card_conjClasses_le_of_model _ (lieModel_twistedD r q hv e) (by simp at hr; omega)
      (by simp [untwistedRank]) (by simpa [ValidLieTypeIndex.fieldOrder] using hq0.symm)
  | _ => exact hbd (by simp [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType, LieTypeIndex.dynkinType, DynkinType.rank])

end NikolovSegal.KeyThm.T1
