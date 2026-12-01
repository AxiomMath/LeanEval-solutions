module

public import LeanEval.Ore.Sporadic.ClassCoverCo3
public import LeanEval.Ore.Sporadic.Co3.NoConjAll
public import LeanEval.Ore.Sporadic.Co3.Cls.C0
public import LeanEval.Ore.Sporadic.Co3.Cls.C1
public import LeanEval.Ore.Sporadic.Co3.Cls.C2
public import LeanEval.Ore.Sporadic.Co3.Cls.C3
public import LeanEval.Ore.Sporadic.Co3.Cls.C4
public import LeanEval.Ore.Sporadic.Co3.Cls.C5
public import LeanEval.Ore.Sporadic.Co3.Cls.C6
public import LeanEval.Ore.Sporadic.Co3.Cls.C7
public import LeanEval.Ore.Sporadic.Co3.Cls.C8
public import LeanEval.Ore.Sporadic.Co3.Cls.C9
public import LeanEval.Ore.Sporadic.Co3.Cls.C10
public import LeanEval.Ore.Sporadic.Co3.Cls.C11
public import LeanEval.Ore.Sporadic.Co3.Cls.C12
public import LeanEval.Ore.Sporadic.Co3.Cls.C13
public import LeanEval.Ore.Sporadic.Co3.Cls.C14
public import LeanEval.Ore.Sporadic.Co3.Cls.C15
public import LeanEval.Ore.Sporadic.Co3.Cls.C16
public import LeanEval.Ore.Sporadic.Co3.Cls.C17
public import LeanEval.Ore.Sporadic.Co3.Cls.C18
public import LeanEval.Ore.Sporadic.Co3.Cls.C19
public import LeanEval.Ore.Sporadic.Co3.Cls.C20
public import LeanEval.Ore.Sporadic.Co3.Cls.C21
public import LeanEval.Ore.Sporadic.Co3.Cls.C22
public import LeanEval.Ore.Sporadic.Co3.Cls.C23
public import LeanEval.Ore.Sporadic.Co3.Cls.C24
public import LeanEval.Ore.Sporadic.Co3.Cls.C25
public import LeanEval.Ore.Sporadic.Co3.Cls.C26
public import LeanEval.Ore.Sporadic.Co3.Cls.C27
public import LeanEval.Ore.Sporadic.Co3.Cls.C28
public import LeanEval.Ore.Sporadic.Co3.Cls.C29
public import LeanEval.Ore.Sporadic.Co3.Cls.C30
public import LeanEval.Ore.Sporadic.Co3.Cls.C31
public import LeanEval.Ore.Sporadic.Co3.Cls.C32
public import LeanEval.Ore.Sporadic.Co3.Cls.C33
public import LeanEval.Ore.Sporadic.Co3.Cls.C34
public import LeanEval.Ore.Sporadic.Co3.Cls.C35
public import LeanEval.Ore.Sporadic.Co3.Cls.C36
public import LeanEval.Ore.Sporadic.Co3.Cls.C37
public import LeanEval.Ore.Sporadic.Co3.Cls.C38
public import LeanEval.Ore.Sporadic.Co3.Cls.C39
public import LeanEval.Ore.Sporadic.Co3.Cls.C40
public import LeanEval.Ore.Sporadic.Co3.Cls.C41
public import LeanEval.Ore.Sporadic.Co3.Cls.P5_6
public import LeanEval.Ore.Sporadic.Co3.Cls.P11_12
public import LeanEval.Ore.Sporadic.Co3.Cls.P24_25
public import LeanEval.Ore.Sporadic.Co3.Cls.P26_27
public import LeanEval.Ore.Sporadic.Co3.Cls.P28_29

/-!
# Co3: Ore's conjecture from the class partition

The 42 representatives `rep i = ⁅ev WA_i, ev WB_i⁆` are commutators, pairwise non-conjugate
(`not_isConj`), with centraliser orders at most `clsCent i` (`cent_le`), and the class sizes add up
to `|Co3|`.
-/

public section

namespace CFSG.LeanEval.Ore.Co3

open CFSG.Sporadic.Schreier.Co3 CFSG.LeanEval.Ore.Co3S CFSG.LeanEval.Ore.Sporadic

attribute [local irreducible] clsWA clsWB clsFX clsA clsOrd clsCent

/-- The `i`-th class representative. -/
noncomputable def rep (i : Fin 42) : co3P :=
  ⟨repP (clsWA.getD i []) (clsWB.getD i []), repP_mem _ _⟩

set_option maxRecDepth 100000 in
theorem rep_mem (i : Fin 42) : rep i ∈ commutatorSet co3P := by
  have ha := ev_mem co3P lt lt_mem (clsWA.getD i [])
  have hb := ev_mem co3P lt lt_mem (clsWB.getD i [])
  exact ⟨⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext rfl⟩

theorem classOK_all (i : ℕ) (hi : i < 42) :
    classOK (clsWA.getD i []) (clsWB.getD i []) (clsOrd.getD i 1) (clsFX.getD i [])
      (clsA.getD i []) (clsCent.getD i 0) = true := by
  interval_cases i
  exacts [classOK_0, classOK_1, classOK_2, classOK_3, classOK_4, classOK_5, classOK_6, classOK_7,
    classOK_8, classOK_9, classOK_10, classOK_11, classOK_12, classOK_13, classOK_14, classOK_15,
    classOK_16, classOK_17, classOK_18, classOK_19, classOK_20, classOK_21, classOK_22,
    classOK_23, classOK_24, classOK_25, classOK_26, classOK_27, classOK_28, classOK_29,
    classOK_30, classOK_31, classOK_32, classOK_33, classOK_34, classOK_35, classOK_36,
    classOK_37, classOK_38, classOK_39, classOK_40, classOK_41]

set_option maxRecDepth 100000 in
theorem cent_le (i : Fin 42) :
    Nat.card (Subgroup.centralizer ({rep i} : Set co3P)) ≤ clsCent.getD i 0 :=
  cent_le_of_classOK (classOK_all i i.2)

theorem nc_5_6 : ¬ IsConj (rep ⟨5, by norm_num⟩) (rep ⟨6, by norm_num⟩) :=
  not_conj_of_noconjOK noconjOK_5_6

theorem nc_11_12 : ¬ IsConj (rep ⟨11, by norm_num⟩) (rep ⟨12, by norm_num⟩) :=
  not_conj_of_noconjOK noconjOK_11_12

theorem nc_24_25 : ¬ IsConj (rep ⟨24, by norm_num⟩) (rep ⟨25, by norm_num⟩) :=
  not_conj_of_noconjOK noconjOK_24_25

theorem nc_26_27 : ¬ IsConj (rep ⟨26, by norm_num⟩) (rep ⟨27, by norm_num⟩) :=
  not_conj_of_noconjOK noconjOK_26_27

theorem nc_28_29 : ¬ IsConj (rep ⟨28, by norm_num⟩) (rep ⟨29, by norm_num⟩) :=
  not_conj_of_noconjOK noconjOK_28_29

theorem nc_key (a b : Fin 42)
    (hab : ((a : ℕ) = 5 ∧ (b : ℕ) = 6 ∨ (a : ℕ) = 11 ∧ (b : ℕ) = 12 ∨
        (a : ℕ) = 24 ∧ (b : ℕ) = 25 ∨ (a : ℕ) = 26 ∧ (b : ℕ) = 27 ∨ (a : ℕ) = 28 ∧ (b : ℕ) = 29)) :
    ¬ IsConj (rep a) (rep b) := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ea : a = ⟨5, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨6, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_5_6
  · have ea : a = ⟨11, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨12, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_11_12
  · have ea : a = ⟨24, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨25, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_24_25
  · have ea : a = ⟨26, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨27, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_26_27
  · have ea : a = ⟨28, by norm_num⟩ := Fin.ext ha
    have eb : b = ⟨29, by norm_num⟩ := Fin.ext hb
    rw [ea, eb]
    exact nc_28_29

theorem not_isConj (i j : Fin 42) (h : i ≠ j) : ¬ IsConj (rep i) (rep j) := by
  have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  by_cases hex : excepted i j = true
  · simp only [excepted, exPairs, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hex
    rcases hex with hex | hex
    · exact nc_key i j hex
    · intro hc
      exact nc_key j i (by rcases hex with h | h | h | h | h <;> simp [h]) hc.symm
  · have hex' : excepted i j = false := by simpa using hex
    exact not_conj_of_fixvec (fixvec_ne i j i.2 j.2 hne hex')

theorem sum_cover : 495766656000 ≤ ∑ i : Fin 42, 495766656000 / clsCent.getD i 0 := by
  rw [Fin.sum_univ_def]
  set_option maxRecDepth 100000 in
  decide +kernel

theorem ore_co3P_of_sub : commutatorSet co3P = Set.univ := by
  refine commutatorSet_eq_univ_of_class_cover_Co3 rep (fun i => clsCent.getD i 0) rep_mem cent_le
    not_isConj ?_
  rw [card_co3P]
  exact sum_cover

end CFSG.LeanEval.Ore.Co3
