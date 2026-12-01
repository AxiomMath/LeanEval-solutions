module

public import LeanEval.Ore.Sporadic.ClassCover
public import LeanEval.Ore.Sporadic.Fi22b.FixAll
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC1_2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC4_5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC10_21
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC11_20
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC12_22
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC28_29
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC39_45
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC58_59
public import LeanEval.Ore.Sporadic.Fi22b.Cls.NC62_63

/-!
# Fi22: Ore's conjecture from the class partition

The 65 representatives `rep i = ⁅ev WA_i, ev WB_i⁆` are commutators, pairwise non-conjugate
(`not_isConj`), with centraliser orders at most `clsCent i` (`cent_le`), and the class sizes add up
to `|Fi22|`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22

open CFSG.Monster.B.Fischer CFSG.LeanEval.Ore.Fi22S CFSG.LeanEval.Ore.Sporadic

attribute [local irreducible] clsWA clsWB clsFX clsA clsOrd clsCent cgL fvL

/-- The `i`-th class representative. -/
noncomputable def rep (i : Fin 65) : fi22P :=
  ⟨repP (clsWA.getD i []) (clsWB.getD i []), repP_mem _ _⟩

set_option maxRecDepth 100000 in
theorem rep_mem (i : Fin 65) : rep i ∈ commutatorSet fi22P := by
  have ha := ev_mem fi22P lt lt_mem (clsWA.getD i [])
  have hb := ev_mem fi22P lt lt_mem (clsWB.getD i [])
  exact ⟨⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext rfl⟩

theorem cent_le (i : Fin 65) :
    Nat.card (Subgroup.centralizer ({rep i} : Set fi22P)) ≤ clsCent.getD i 0 :=
  (facts_all i i.2).1

theorem nc_1_2 : ¬ IsConj (rep ⟨1, by norm_num⟩) (rep ⟨2, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_1_2

theorem nc_4_5 : ¬ IsConj (rep ⟨4, by norm_num⟩) (rep ⟨5, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_4_5

theorem nc_10_21 : ¬ IsConj (rep ⟨10, by norm_num⟩) (rep ⟨21, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_10_21

theorem nc_11_20 : ¬ IsConj (rep ⟨11, by norm_num⟩) (rep ⟨20, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_11_20

theorem nc_12_22 : ¬ IsConj (rep ⟨12, by norm_num⟩) (rep ⟨22, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_12_22

theorem nc_28_29 : ¬ IsConj (rep ⟨28, by norm_num⟩) (rep ⟨29, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_28_29

theorem nc_39_45 : ¬ IsConj (rep ⟨39, by norm_num⟩) (rep ⟨45, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_39_45

theorem nc_58_59 : ¬ IsConj (rep ⟨58, by norm_num⟩) (rep ⟨59, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_58_59

theorem nc_62_63 : ¬ IsConj (rep ⟨62, by norm_num⟩) (rep ⟨63, by norm_num⟩) :=
  not_conj_of_noconjOK2 noconjOK_62_63

theorem nc_key (a b : Fin 65) (hab : ((a : ℕ) = 1 ∧ (b : ℕ) = 2) ∨ ((a : ℕ) = 4 ∧ (b : ℕ) = 5) ∨ ((a : ℕ) = 10 ∧ (b : ℕ) = 21) ∨ ((a : ℕ) = 11 ∧ (b : ℕ) = 20) ∨ ((a : ℕ) = 12 ∧ (b : ℕ) = 22) ∨ ((a : ℕ) = 28 ∧ (b : ℕ) = 29) ∨ ((a : ℕ) = 39 ∧ (b : ℕ) = 45) ∨ ((a : ℕ) = 58 ∧ (b : ℕ) = 59) ∨ ((a : ℕ) = 62 ∧ (b : ℕ) = 63)) :
    ¬ IsConj (rep a) (rep b) := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ea : a = ⟨1, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨2, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_1_2
  · have ea : a = ⟨4, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨5, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_4_5
  · have ea : a = ⟨10, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨21, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_10_21
  · have ea : a = ⟨11, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨20, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_11_20
  · have ea : a = ⟨12, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨22, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_12_22
  · have ea : a = ⟨28, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨29, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_28_29
  · have ea : a = ⟨39, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨45, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_39_45
  · have ea : a = ⟨58, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨59, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_58_59
  · have ea : a = ⟨62, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨63, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_62_63

theorem not_isConj (i j : Fin 65) (h : i ≠ j) : ¬ IsConj (rep i) (rep j) := by
  have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  by_cases hex : excepted i j = true
  · simp only [excepted, exPairs, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hex
    rcases hex with hex | hex
    · exact nc_key i j (by rcases hex with h | h | h | h | h | h | h | h | h <;> simp [h])
    · intro hc
      exact nc_key j i (by rcases hex with h | h | h | h | h | h | h | h | h <;> simp [h]) hc.symm
  · have hex' : excepted i j = false := by simpa using hex
    have hp := List.all_eq_true.1 (List.all_eq_true.1 pairsOK i (List.mem_range.2 i.2)) j
      (List.mem_range.2 j.2)
    simp only [Bool.or_eq_true, beq_iff_eq, hex', Bool.false_eq_true, or_false, bne_iff_ne, ne_eq] at hp
    rcases hp with hp | hp
    · exact absurd hp hne
    · obtain ⟨-, hi1, hi2⟩ := facts_all i i.2
      obtain ⟨-, hj1, hj2⟩ := facts_all j j.2
      refine not_conj_of_fvec (a := rep i) (b := rep j) hi2 hj2 ?_
      rw [hi1, hj1]; exact hp

theorem sum_cover : 64561751654400 ≤ ∑ i : Fin 65, 64561751654400 / clsCent.getD i 0 := by
  rw [Fin.sum_univ_def]
  set_option maxRecDepth 100000 in
  decide +kernel

theorem cent_pos : ∀ i : Fin 65, 0 < clsCent.getD i 0 := by
  decide +kernel

theorem ore_fi22P_of_sub : commutatorSet fi22P = Set.univ := by
  refine commutatorSet_eq_univ_of_class_cover rep (fun i => clsCent.getD i 0) cent_pos cent_le
    not_isConj ?_ rep_mem
  rw [card_fi22P]
  have := sum_cover
  norm_num at this ⊢
  exact this

end CFSG.LeanEval.Ore.Fi22
