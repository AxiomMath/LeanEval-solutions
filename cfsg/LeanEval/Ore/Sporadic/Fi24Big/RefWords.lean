module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkCount3
public import LeanEval.Ore.Sporadic.Fi24Big.DeadN

/-!
# Fi24' count invariants: the point words of `refPts`

`hQOf W hbs ord i wz` lists letter words for the points of `refPts τ ord i z` (`wz` reaches `piF z`
from `0`), so that `histRefuted_sound` applies to a representative given only by its word.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def hQOf (W : List ℕ) (hbs : List (List ℕ)) (ord i : ℕ) (wz : List ℕ) : List (List ℕ) :=
  (List.range i).map (fun j => hbs.getD j []) ++
    (List.range ord).map (fun e => pw W e ++ wz) ++
    (List.range i).flatMap (fun j => (List.range' 1 (ord - 1)).map (fun e => pw W e ++ hbs.getD j []))

/-- a word `w` reaches the corpus coordinate `piF p` from `0` -/
@[expose] def WGood (w : List ℕ) (p : ℕ) : Prop := (∀ l ∈ w, l < 26) ∧ evW w 0 = piF p

theorem app_pow_iter (τ : P 306936) (e z : ℕ) : app (τ ^ e) z = (app τ)^[e] z := by
  induction e generalizing z with
  | zero => simp [app_one]
  | succ e ih => rw [pow_succ, app_mul, ih, Function.iterate_succ_apply]

theorem refPts_good {τ : P 306936} {W : List ℕ} {hbs : List (List ℕ)} {ord i z : ℕ} {wz : List ℕ}
    (hr : ∀ l ∈ W, l < 26) (hτ : ∀ z < 306936, app τ z = piF (evW W (piF z)))
    (hi : i ≤ 6) (hhb : ∀ j < i, (∀ l ∈ hbs.getD j [], l < 26) ∧ evW (hbs.getD j []) 0 = cb[j]!)
    (hz : z < 306936) (hwz : WGood wz z) :
    List.Forall₂ WGood (hQOf W hbs ord i wz) (refPts τ ord i z) := by
  unfold hQOf refPts
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · rw [List.forall₂_map_left_iff]
    apply List.forall₂_same.2
    intro j hj
    have hj' := List.mem_range.1 hj
    refine ⟨(hhb j hj').1, ?_⟩
    rw [(hhb j hj').2, piF_base j (by omega)]
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.2
    intro e _
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact pw_lt26 hr e l hl
      · exact hwz.1 l hl
    · rw [evW_append, evW_pw, hwz.2, app_pow_iter]
      obtain ⟨h1, _⟩ := iterF (F := app τ) hr hτ e z hz
      rw [h1, piF_invol]
  · refine List.rel_flatMap (R := fun a b => a = b ∧ a < i)
      (List.forall₂_same.2 (fun x hx => ⟨rfl, List.mem_range.1 hx⟩)) ?_
    rintro j j' ⟨rfl, hj⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.2
    intro e _
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact pw_lt26 hr e l hl
      · exact (hhb j hj).1 l hl
    · rw [evW_append, evW_pw, (hhb j hj).2, app_pow_iter]
      have hjc : cb[j]! < 306936 := cb_lt j (by omega)
      have hp : piF j = cb[j]! := piF_base j (by omega)
      obtain ⟨h1, _⟩ := iterF (F := app τ) hr hτ e j (by omega)
      rw [h1, piF_invol, hp]

end CFSG.LeanEval.Ore.Fi24S
