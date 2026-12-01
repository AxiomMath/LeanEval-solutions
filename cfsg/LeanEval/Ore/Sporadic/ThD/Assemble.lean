module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThD.Bridge3
public import LeanEval.Ore.Sporadic.ThD.Bridge3A
public import LeanEval.Ore.Sporadic.ThD.Conc
public import LeanEval.Ore.Sporadic.ThD.Bridge39
public import LeanEval.Ore.Sporadic.ThD.Order39
public import LeanEval.Ore.Sporadic.ThD.Bridge19
public import LeanEval.Ore.Sporadic.ThD.Bridge21
public import LeanEval.Ore.Sporadic.ThD.Bridge1428
public import LeanEval.Ore.Sporadic.ThD.RepsSorry
public import LeanEval.Ore.Sporadic.ThD.Rep27

/-!
# Th, Ore: the chosen representatives
-/

public section

namespace CFSG.LeanEval.Ore.ThD

theorem rep_all (i : Fin 48) : HasRep i := by
  fin_cases i
  exacts [rep_1a, rep_2a, rep_3a, rep_3b, rep_3c, rep_4a, rep_4b, rep_5a, rep_6a, rep_6b, rep_6c, rep_7a, rep_8a, rep_8b, rep_9a, rep_9b, rep_9c, rep_10a, rep_12a, rep_12b, rep_12c, rep_12d, rep_13a, rep_14a, rep_15a, rep_15b, rep_18a, rep_18b, rep_19a, rep_20a, rep_21a, rep_24a, rep_24b, rep_24c, rep_24d, rep_27a, rep_27b, rep_27c, rep_28a, rep_30a, rep_30b, rep_31.1, rep_31.2, rep_36a, rep_36b, rep_36c, rep_39.1, rep_39.2]

/-- the chosen representatives before the `31b` adjustment: the concrete element (`concEl`) when one was
delivered, otherwise a choice from `rep_all` -/
noncomputable def reps0 (i : Fin 48) : ThG :=
  match h : concEl i with
  | some r => r
  | none => Classical.choose (rep_all i)

theorem reps0_spec (i : Fin 48) : RepSpec i (reps0 i) := by
  unfold reps0
  split
  · rename_i r h; exact concEl_spec i r h
  · exact Classical.choose_spec (rep_all i)

theorem reps0_order (i : Fin 48) : orderOf (reps0 i) = ord i := (reps0_spec i).1

theorem reps0_card (i : Fin 48) : Nat.card (Subgroup.centralizer {reps0 i}) ≤ cc i :=
  (reps0_spec i).2.1

theorem reps0_fixRkN (i : Fin 48) (n a : ℕ) (h : (n, a) ∈ rkTab i) : fixRkN (reps0 i) n = a :=
  (reps0_spec i).2.2 (n, a) h

theorem reps0_of_concEl {i : Fin 48} {r : ThG} (h : concEl i = some r) : reps0 i = r := by
  unfold reps0
  split <;> simp_all

theorem reps0_46_order : orderOf (reps0 46) = 39 := by simpa [ord] using reps0_order 46

theorem ex39 : ∃ s : ThG, orderOf s = 39 ∧ ¬ IsConj (reps0 46) s :=
  haveI := finite_thG
  exists_nonconj_pow card_thG (reps0 46) reps0_46_order fun z hz => card_cent_13_le z hz

/-- `39b`: an element of order 39 not conjugate to `reps0 46` -/
noncomputable def s39 : ThG := Classical.choose ex39

theorem s39_order : orderOf s39 = 39 := (Classical.choose_spec ex39).1

theorem s39_nc : ¬ IsConj (reps0 46) s39 := (Classical.choose_spec ex39).2

theorem s39_card : Nat.card (Subgroup.centralizer {s39}) ≤ 39 := by
  haveI := finite_thG
  have h3 : orderOf (s39 ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), s39_order]; norm_num
  exact (card_centralizer_pow_le s39 3).trans (card_cent_13_le _ h3)

/-- the chosen representatives; `31b` is taken to be the inverse of `31a`, and `39b` is a non-conjugate
partner of `39a` -/
noncomputable def reps (i : Fin 48) : ThG :=
  if i = 42 then (reps0 41)⁻¹ else if i = 47 then s39 else reps0 i

theorem reps_of_ne {i : Fin 48} (h1 : i ≠ 42) (h2 : i ≠ 47) : reps i = reps0 i := by
  simp [reps, h1, h2]

theorem reps_order (i : Fin 48) : orderOf (reps i) = ord i := by
  by_cases h : i = 42
  · subst h
    simp only [reps, if_true, orderOf_inv]
    exact reps0_order 41
  · by_cases h2 : i = 47
    · subst h2
      simp only [reps, if_neg h, if_true]
      simpa [ord] using s39_order
    · simp only [reps, if_neg h, if_neg h2]
      exact reps0_order i

theorem reps_card (i : Fin 48) : Nat.card (Subgroup.centralizer {reps i}) ≤ cc i := by
  by_cases h : i = 42
  · subst h
    simp only [reps, if_true]
    rw [card_centralizer_inv]
    exact reps0_card 41
  · by_cases h2 : i = 47
    · subst h2
      simp only [reps, if_neg h, if_true]
      simpa [cc] using s39_card
    · simp only [reps, if_neg h, if_neg h2]
      exact reps0_card i

theorem reps_eq_reps0 (i : Fin 48) (h1 : i ≠ 42) (h2 : i ≠ 47) : reps i = reps0 i := by
  simp [reps, h1, h2]

theorem reps_41 : reps 41 = reps0 41 := by simp [reps]

theorem reps_42 : reps 42 = (reps0 41)⁻¹ := by simp [reps]

theorem reps_46 : reps 46 = reps0 46 := by simp [reps]

theorem reps_47 : reps 47 = s39 := by simp [reps]

end CFSG.LeanEval.Ore.ThD
