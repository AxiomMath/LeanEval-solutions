module

public import Mathlib.GroupTheory.Sylow
public import LeanEval.Ore.Sporadic.M12H3.Cent

public section

namespace CFSG.LeanEval.Ore.M12H3

open CFSG.GH74.M12.Hyp CFSG.RankThree.PartTwo.Toolkit.M12 CFSG.KC.M12Cent Subgroup

@[expose] def PT : List (List Nat) := PW.map wordN

theorem PT_len : PT.length = 27 := by decide +kernel
theorem PT_nodup : PT.Nodup := by decide +kernel
theorem PT_tid : tid ∈ PT := by decide +kernel
theorem PT_closed : ∀ s ∈ PT, ∀ t ∈ PT, tmul s t ∈ PT := by decide +kernel
theorem PT_inv : ∀ s ∈ PT, tinv s ∈ PT := by decide +kernel
theorem PT_conj : ∀ i ∈ List.range 27, PT.getD i [] = tid ∨
    conjN (CW.getD i []) (PT.getD i []) = wordN repA ∨
    conjN (CW.getD i []) (PT.getD i []) = wordN repB := by decide +kernel

/-- An explicit subgroup of order 27 of `M12`. -/
@[expose] def P0 : Subgroup G12 where
  carrier := {x | tbl x.1 ∈ PT}
  mul_mem' := fun {a b} ha hb => by
    show tbl (a * b).1 ∈ PT
    rw [tblG_mul]
    exact PT_closed _ ha _ hb
  one_mem' := by
    show tbl (1 : G12).1 ∈ PT
    rw [tblG_one]
    exact PT_tid
  inv_mem' := fun {a} ha => by
    show tbl a⁻¹.1 ∈ PT
    rw [tblG_inv]
    exact PT_inv _ ha

theorem mem_P0 {x : G12} : x ∈ P0 ↔ tbl x.1 ∈ PT := Iff.rfl

theorem PW_len : PW.length = 27 := by decide +kernel

theorem wG_mem_P0 (i : Nat) (hi : i < 27) : wG (PW.getD i []) ∈ P0 := by
  rw [mem_P0, tbl_wG]
  have hi' : i < PW.length := by rw [PW_len]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  exact List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩

theorem card_P0 : Nat.card P0 = 27 := by
  apply le_antisymm
  · have hf : Function.Injective fun x : P0 =>
        (⟨PT.idxOf (tbl x.1.1), by
          have := List.idxOf_lt_length_iff.2 (mem_P0.1 x.2)
          rw [PT_len] at this
          exact this⟩ : Fin 27) := by
      intro x y h
      have h' := congrArg Fin.val h
      simp only at h'
      have hx := mem_P0.1 x.2
      have hy := mem_P0.1 y.2
      have : tbl x.1.1 = tbl y.1.1 := by
        have := List.idxOf_inj (x := tbl x.1.1) (y := tbl y.1.1) (l := PT) hx
        exact this.1 h'
      exact Subtype.ext (eq_iff_tbl.2 this)
    have := Nat.card_le_card_of_injective _ hf
    rwa [Nat.card_eq_fintype_card (α := Fin 27), Fintype.card_fin] at this
  · have hf : Function.Injective fun i : Fin 27 =>
        (⟨wG (PW.getD i []), wG_mem_P0 i i.2⟩ : P0) := by
      intro i j h
      have h' := congrArg (fun u : P0 => tbl u.1.1) h
      simp only [tbl_wG] at h'
      have hi : (i : Nat) < PT.length := by rw [PT_len]; exact i.2
      have hj : (j : Nat) < PT.length := by rw [PT_len]; exact j.2
      have e : ∀ k : Fin 27, wordN (PW.getD k []) = PT[(k : Nat)]'(by rw [PT_len]; exact k.2) := by
        intro k
        unfold PT
        rw [List.getElem_map, List.getD_eq_getElem _ _ (by rw [PW_len]; exact k.2)]
      rw [e, e] at h'
      exact Fin.ext ((PT_nodup.getElem_inj_iff).1 h')
    have := Nat.card_le_card_of_injective _ hf
    rwa [Nat.card_eq_fintype_card (α := Fin 27), Fintype.card_fin] at this

end CFSG.LeanEval.Ore.M12H3

end
