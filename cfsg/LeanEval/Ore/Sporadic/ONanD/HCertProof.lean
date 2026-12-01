module

public import LeanEval.Ore.Sporadic.ONanD.HCertBase
public import LeanEval.Ore.Sporadic.ONanD.HCertCk0
public import LeanEval.Ore.Sporadic.ONanD.HCertCk1
public import LeanEval.Ore.Sporadic.ONanD.HCertCk2
public import LeanEval.Ore.Sporadic.ONanD.HCertCk3
public import LeanEval.Ore.Sporadic.ONanD.HCertCk4

/-!
# O'Nan: `hcert`, the `H`-class certificate of the classes meeting `H`
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON CFSG.LeanEval.Ore.ONK

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem conjCheck_all : ∀ m < 25, conjCheck m = true := by
  intro m hm
  interval_cases m
  · exact conjCheck_0
  · exact conjCheck_1
  · exact conjCheck_2
  · exact conjCheck_3
  · exact conjCheck_4
  · exact conjCheck_5
  · exact conjCheck_6
  · exact conjCheck_7
  · exact conjCheck_8
  · exact conjCheck_9
  · exact conjCheck_10
  · exact conjCheck_11
  · exact conjCheck_12
  · exact conjCheck_13
  · exact conjCheck_14
  · exact conjCheck_15
  · exact conjCheck_16
  · exact conjCheck_17
  · exact conjCheck_18
  · exact conjCheck_19
  · exact conjCheck_20
  · exact conjCheck_21
  · exact conjCheck_22
  · exact conjCheck_23
  · exact conjCheck_24

theorem tbl_len : ∀ i : Fin 30, i ≠ 0 → noFix i = false → (fuseT i).length = (hcL i).length := by
  decide

theorem tbl_lt : ∀ i : Fin 30, ∀ m ∈ fuseT i, m < 25 := by decide

theorem tbl_nodup : ∀ i : Fin 30, (fuseT i).Nodup := by decide

theorem tbl_cen : ∀ i : Fin 30, i ≠ 0 → noFix i = false →
    (fuseT i).map (fun m => hCen.getD m 0) = hcL i := by decide

theorem tbl_fuse : ∀ i : Fin 30, ∀ m ∈ fuseT i, fuseI.getD m 0 = i.val := by decide

theorem hcert_proof (i : Fin 30) (hi0 : i ≠ 0) (hi : noFix i = false) :
    ∃ k : Fin (hcL i).length → H, (∀ a b, a ≠ b → ¬ IsConj (k a) (k b)) ∧
      (∀ j, Nat.card (Subgroup.centralizer ({k j} : Set H)) ≤ (hcL i)[j]) ∧
      (∀ j, IsConj ((k j : H) : J) (rep i)) := by
  obtain ⟨r, hrw, hr1, hrc, hrn, -⟩ := onan_H_classes
  have hlen := tbl_len i hi0 hi
  have hcen := tbl_cen i hi0 hi
  have hjl : ∀ j : Fin (hcL i).length, j.val < (fuseT i).length := fun j => lt_of_lt_of_eq j.2 hlen.symm
  let mi : Fin (hcL i).length → Fin 25 := fun j => ⟨(fuseT i)[j.val]'(hjl j), tbl_lt i _ (List.getElem_mem _)⟩
  refine ⟨fun j => r (mi j), ?_, ?_, ?_⟩
  · intro a b hab
    refine hrn (mi a) (mi b) ?_
    intro h
    apply hab
    have h1 : (fuseT i)[a.val]'(hjl a) = (fuseT i)[b.val]'(hjl b) := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff (tbl_nodup i)).1 h1)
  · intro j
    refine le_trans (hrc (mi j)) (le_of_eq ?_)
    have e := List.getElem_of_eq hcen
      (show j.val < ((fuseT i).map (fun m => hCen.getD m 0)).length by simpa using hjl j)
    simp only [List.getElem_map] at e
    exact e
  · intro j
    have hm := tbl_fuse i _ (List.getElem_mem (hjl j))
    have hc := conj_of_check (mi j).val i hm (conjCheck_all _ (mi j).2)
    rw [hrw]
    exact hc

end CFSG.LeanEval.Ore.ONanD
