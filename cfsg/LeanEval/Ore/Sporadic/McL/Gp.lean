module

public import LeanEval.Ore.Sporadic.McL.OrbCheck

/-! # Certificate chunk for McLaughlin group McL

One slice of the kernel-checked certificate used in the Ore argument for McLaughlin group McL (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `mclFacts`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open Equiv CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.Sporadic.McL
  CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem mclFacts : GpFacts data Gp (ρ a) (ρ b) where
  hmn := by decide
  closure := Gp_closure
  hA := cd_ρ_a
  hAi := cd_ρ_a_inv
  hB := cd_ρ_b
  hBi := cd_ρ_b_inv
  orb := by
    intro i hi x hx hfix
    obtain ⟨g', rfl⟩ := (mem_Gp_iff x).1 hx
    have hfix' : ∀ j < i, idx 275 g' j = j := fun j hj => by
      have e : app (n := data.n) (ρ g') j = idx 275 g' j := app_ρ g' j
      rw [← e]; exact hfix j hj
    obtain ⟨k, hk, hkp⟩ := orbit_mem' g' i hi hfix'
    have horb := orbOK_true
    unfold orbOK at horb
    simp only [List.all_eq_true, List.mem_range] at horb
    have hmem := horb i hi k hk
    simp only [List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    have e : app (n := data.n) (ρ g') i = idx 275 g' i := app_ρ g' i
    rw [e, ← hkp, hqe]
    exact hq
  base := by
    intro x hx hfix
    obtain ⟨g', rfl⟩ := (mem_Gp_iff x).1 hx
    have : g' = 1 := base_eq_one g' fun j hj => by
      have e : app (n := data.n) (ρ g') j = idx 275 g' j := app_ρ g' j
      rw [← e]; exact hfix j hj
    rw [this]; exact map_one ρ
  card := card_Gp

end CFSG.LeanEval.Ore.McLS
