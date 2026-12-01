module

public import LeanEval.Ore.Sporadic.ONanD.Rep
public import LeanEval.Ore.Sporadic.ONanD.HCertProof
public import LeanEval.Ore.Sporadic.ONS.Word
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n16a_16dFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n16b_16cFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n19a_19bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n19a_19cFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n19b_19cFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n20a_20bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n28a_28bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.n31a_31bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c5aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c8bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c10aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c11aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c15aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c15bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16cFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c20aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c20bFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c31aFinal
public import LeanEval.Ore.Sporadic.ONS.Cls2.c31bFinal

/-!
# O'Nan: the sorried per-class inputs (to be filled by certificates / searches)

Everything below is a statement about the concrete elements `rep i = [evalWord (Utab i), evalWord (Vtab i)]`.
-/

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

/-- the `H`-class certificate of the classes meeting `H` (worker 920ff84b, branch s-ONan-K): pairwise
`H`-non-conjugate `k j ∈ H`, `|C_H (k j)| ≤ hcL i [j]`, each `J`-conjugate to `rep i`. -/
theorem hcert (i : Fin 30) (hi0 : i ≠ 0) (hi : noFix i = false) :
    ∃ k : Fin (hcL i).length → H, (∀ a b, a ≠ b → ¬ IsConj (k a) (k b)) ∧
      (∀ j, Nat.card (Subgroup.centralizer {k j}) ≤ (hcL i)[j]) ∧
      (∀ j, IsConj ((k j : H) : J) (rep i)) := by
  exact hcert_proof i hi0 hi

theorem letterW_eq (l : ℕ) : ONS.letterW l = FixKit.ONJ.letterJ l := by
  rcases l with _ | _ | _ | _ | l <;> rfl

theorem rep_eq_repW (i : Fin 30) : rep i = ONS.repW (Utab i) (Vtab i) := by
  have h : ∀ w : List ℕ, evalWord w = ONS.evalW w := fun w => by
    unfold evalWord ONS.evalW
    congr 1
    try exact List.map_congr_left fun l _ => (letterW_eq l).symm
  unfold rep ONS.repW
  simp only [h]

theorem cent_of {i : Fin 30} {U V : List ℕ} {c : ℕ} (hU : Utab i = U) (hV : Vtab i = V)
    (hc : cTab i = c) (h : Nat.card (Subgroup.centralizer ({ONS.repW U V} : Set J)) ≤ c) :
    Nat.card (Subgroup.centralizer {rep i}) ≤ cTab i := by
  subst hU hV
  rw [hc, rep_eq_repW]
  exact h

/-- the twelve classes with no fixed line (direct forced-base search, `ONS`) -/
theorem cent_nofix (i : Fin 30) (hi : noFix i = true) :
    Nat.card (Subgroup.centralizer {rep i}) ≤ cTab i := by
  fin_cases i
  all_goals first | (exfalso; revert hi; decide) | skip
  · exact cent_of rfl rfl rfl ONS.c5a.cent_le
  · exact cent_of rfl rfl rfl ONS.c8b.cent_le
  · exact cent_of rfl rfl rfl ONS.c10a.cent_le
  · exact cent_of rfl rfl rfl ONS.c11a.cent_le
  · exact cent_of rfl rfl rfl ONS.c15a.cent_le
  · exact cent_of rfl rfl rfl ONS.c15b.cent_le
  · exact cent_of rfl rfl rfl ONS.c16b.cent_le
  · exact cent_of rfl rfl rfl ONS.c16c.cent_le
  · exact cent_of rfl rfl rfl ONS.c20a.cent_le
  · exact cent_of rfl rfl rfl ONS.c20b.cent_le
  · exact cent_of rfl rfl rfl ONS.c31a.cent_le
  · exact cent_of rfl rfl rfl ONS.c31b.cent_le

theorem noconj_of {i j : Fin 30} {Ui Vi Uj Vj : List ℕ} (hUi : Utab i = Ui) (hVi : Vtab i = Vi)
    (hUj : Utab j = Uj) (hVj : Vtab j = Vj)
    (h : ¬ IsConj (ONS.repW Ui Vi) (ONS.repW Uj Vj)) : ¬ IsConj (rep i) (rep j) := by
  subst hUi hVi hUj hVj
  rw [rep_eq_repW, rep_eq_repW]
  exact h

theorem p15_16 : ¬ IsConj (rep 15) (rep 16) :=
  noconj_of rfl rfl rfl rfl ONS.n15a_15b.noconj

theorem p16_15 : ¬ IsConj (rep 16) (rep 15) := fun h => p15_16 h.symm

theorem p17_20 : ¬ IsConj (rep 17) (rep 20) :=
  noconj_of rfl rfl rfl rfl ONS.n16a_16d.noconj

theorem p20_17 : ¬ IsConj (rep 20) (rep 17) := fun h => p17_20 h.symm

theorem p18_19 : ¬ IsConj (rep 18) (rep 19) :=
  noconj_of rfl rfl rfl rfl ONS.n16b_16c.noconj

theorem p19_18 : ¬ IsConj (rep 19) (rep 18) := fun h => p18_19 h.symm

theorem p21_22 : ¬ IsConj (rep 21) (rep 22) :=
  noconj_of rfl rfl rfl rfl ONS.n19a_19b.noconj

theorem p22_21 : ¬ IsConj (rep 22) (rep 21) := fun h => p21_22 h.symm

theorem p21_23 : ¬ IsConj (rep 21) (rep 23) :=
  noconj_of rfl rfl rfl rfl ONS.n19a_19c.noconj

theorem p23_21 : ¬ IsConj (rep 23) (rep 21) := fun h => p21_23 h.symm

theorem p22_23 : ¬ IsConj (rep 22) (rep 23) :=
  noconj_of rfl rfl rfl rfl ONS.n19b_19c.noconj

theorem p23_22 : ¬ IsConj (rep 23) (rep 22) := fun h => p22_23 h.symm

theorem p24_25 : ¬ IsConj (rep 24) (rep 25) :=
  noconj_of rfl rfl rfl rfl ONS.n20a_20b.noconj

theorem p25_24 : ¬ IsConj (rep 25) (rep 24) := fun h => p24_25 h.symm

theorem p26_27 : ¬ IsConj (rep 26) (rep 27) :=
  noconj_of rfl rfl rfl rfl ONS.n28a_28b.noconj

theorem p27_26 : ¬ IsConj (rep 27) (rep 26) := fun h => p26_27 h.symm

theorem p28_29 : ¬ IsConj (rep 28) (rep 29) :=
  noconj_of rfl rfl rfl rfl ONS.n31a_31b.noconj

theorem p29_28 : ¬ IsConj (rep 29) (rep 28) := fun h => p28_29 h.symm

@[expose] def twinList : List (ℕ × ℕ) := [(15, 16), (16, 15), (17, 20), (20, 17), (18, 19), (19, 18), (21, 22), (22, 21), (21, 23), (23, 21), (22, 23), (23, 22), (24, 25), (25, 24), (26, 27), (27, 26), (28, 29), (29, 28)]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem twin_cases : ∀ i j : Fin 30, i ≠ j → ordTab i = ordTab j → fixTab i = fixTab j →
    (i.val, j.val) ∈ twinList := by
  decide +kernel

/-- non-conjugacy of distinct classes with the same element order and the same number of fixed lines
(Galois-twin pairs; each pair by the forced-base search of `ONS`) -/
theorem noconj_twin (i j : Fin 30) (hij : i ≠ j) (ho : ordTab i = ordTab j)
    (hf : fixTab i = fixTab j) : ¬ IsConj (rep i) (rep j) := by
  have hm := twin_cases i j hij ho hf
  simp only [twinList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : i = ⟨15, (by norm_num : 15 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨16, (by norm_num : 16 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p15_16
  · have e1 : i = ⟨16, (by norm_num : 16 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨15, (by norm_num : 15 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p16_15
  · have e1 : i = ⟨17, (by norm_num : 17 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨20, (by norm_num : 20 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p17_20
  · have e1 : i = ⟨20, (by norm_num : 20 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨17, (by norm_num : 17 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p20_17
  · have e1 : i = ⟨18, (by norm_num : 18 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨19, (by norm_num : 19 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p18_19
  · have e1 : i = ⟨19, (by norm_num : 19 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨18, (by norm_num : 18 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p19_18
  · have e1 : i = ⟨21, (by norm_num : 21 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨22, (by norm_num : 22 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p21_22
  · have e1 : i = ⟨22, (by norm_num : 22 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨21, (by norm_num : 21 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p22_21
  · have e1 : i = ⟨21, (by norm_num : 21 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨23, (by norm_num : 23 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p21_23
  · have e1 : i = ⟨23, (by norm_num : 23 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨21, (by norm_num : 21 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p23_21
  · have e1 : i = ⟨22, (by norm_num : 22 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨23, (by norm_num : 23 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p22_23
  · have e1 : i = ⟨23, (by norm_num : 23 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨22, (by norm_num : 22 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p23_22
  · have e1 : i = ⟨24, (by norm_num : 24 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨25, (by norm_num : 25 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p24_25
  · have e1 : i = ⟨25, (by norm_num : 25 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨24, (by norm_num : 24 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p25_24
  · have e1 : i = ⟨26, (by norm_num : 26 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨27, (by norm_num : 27 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p26_27
  · have e1 : i = ⟨27, (by norm_num : 27 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨26, (by norm_num : 26 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p27_26
  · have e1 : i = ⟨28, (by norm_num : 28 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨29, (by norm_num : 29 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p28_29
  · have e1 : i = ⟨29, (by norm_num : 29 < 30)⟩ := Fin.ext h1
    have e2 : j = ⟨28, (by norm_num : 28 < 30)⟩ := Fin.ext h2
    subst e1
    subst e2
    exact p29_28

end CFSG.LeanEval.Ore.ONanD
