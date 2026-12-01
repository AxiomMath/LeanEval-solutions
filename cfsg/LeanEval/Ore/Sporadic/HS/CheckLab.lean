module

public import LeanEval.Ore.Sporadic.HS.Search
public import LeanEval.Ore.Sporadic.HS.Checks

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `li1a`, `li1b`, `li2`, `labInv`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

theorem li1a : ELS1.all (fun e => (List.range 1100).all fun x => labF 1 (ev e.F x) == labF 1 x) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem li1b : ELS2.all (fun e => (List.range 1100).all fun x => labF 1 (ev e.F x) == labF 1 x) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem li2 : ELS2.all (fun e => (List.range 1100).all fun x => labF 2 (ev e.F x) == labF 2 x) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem labInv : LabInv := by
  intro lam h1 h3
  apply lab_inv chainChecks lam h3
  intro j hlj hj3 e he x hx
  have hmem : ∀ l : List TE, l.all (fun e => (List.range 1100).all fun x => labF lam (ev e.F x) == labF lam x) = true → e ∈ l → labF lam (ev e.F x) = labF lam x := by
    intro l hl he'
    have := (List.all_eq_true.1 hl) e he'
    have := (List.all_eq_true.1 this) x (List.mem_range.2 hx)
    simpa using this
  rcases (by omega : lam = 1 ∨ lam = 2 ∨ lam = 3) with rfl | rfl | rfl
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact hmem _ li1a he
    · exact hmem _ li1b he
  · have : j = 2 := by omega
    subst this
    exact hmem _ li2 he
  · omega

end CFSG.LeanEval.Ore.HS
