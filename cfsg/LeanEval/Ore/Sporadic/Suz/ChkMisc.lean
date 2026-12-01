module

public import LeanEval.Ore.Sporadic.Suz.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp

/-! # Certificate chunk for Suzuki group Suz

One slice of the kernel-checked certificate used in the Ore argument for Suzuki group Suz (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `fc_all`, `sumOK_true`, `decomp_rest`, `decomp_prod`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast.Suz

set_option maxRecDepth 1000000

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem fc_all : data.fcOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sumOK_true : data.sumOK = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem decomp_rest : [1, 2, 3, 4, 5].all data.decompLevel = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem decomp_prod : decide (data.prodA 0 data.m = data.order) = true := by decide +kernel


end CFSG.LeanEval.Ore.CertKitFast.Suz
