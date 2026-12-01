module

public import LeanEval.Ore.Sporadic.HS.Tree
public import LeanEval.Ore.Sporadic.HS.DataT0
public import LeanEval.Ore.Sporadic.HS.DataT1
public import LeanEval.Ore.Sporadic.HS.DataT2
public import LeanEval.Ore.Sporadic.HS.Chain

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `z0`, `z1`, `z2`, `fix1` …: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.LeanEval.Ore.Class

theorem z0 : (ELS0.getD 0 TE0).beq idTE = true := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem z1 : (ELS1.getD 0 TE0).beq idTE = true := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem z2 : (ELS2.getD 0 TE0).beq idTE = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem fix1 : ELS1.all (fun e => ev e.F 0 == 0) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem fix2 : ELS2.all (fun e => ev e.F 0 == 0 && ev e.F 1 == 1) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem nd0 : maskGo 0 (ELS0.map fun e => ev e.F 0) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem nd1 : maskGo 0 (ELS1.map fun e => ev e.F 1) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem nd2 : maskGo 0 (ELS2.map fun e => ev e.F 2) = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem len0 : ELS0.length = 1100 := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem len1 : ELS1.length = 280 := by
  set_option maxRecDepth 100000 in
  decide +kernel
theorem len2 : ELS2.length = 144 := by
  set_option maxRecDepth 100000 in
  decide +kernel

end CFSG.LeanEval.Ore.HS
