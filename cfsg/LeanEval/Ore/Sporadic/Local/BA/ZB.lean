module

public import LeanEval.Ore.Sporadic.Local.BA.Inst
public import CFSG.Monster.B.Final.Max2Nodes

/-!
# B re-plan E1: `centralizer {zB} = KB` and `dB ^ 24 = zB`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint

theorem unop_comm_iff (y : Sbp) :
    op xbar * y = y * op xbar ↔ y.unop ∈ Subgroup.centralizer ({xbar} : Set Cbar) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h2 := congrArg MulOpposite.unop h
    rw [unop_mul, unop_mul, unop_op] at h2
    exact h2
  · intro h
    apply MulOpposite.unop_injective
    rw [unop_mul, unop_mul, unop_op]
    exact h

/-- the centraliser of the central involution `zB` of `KB` is `KB` -/
theorem centralizer_zB : Subgroup.centralizer ({zB} : Set NativeSporadic.B) = KB := by
  ext x
  have e : zB * x = x * zB ↔ op xbar * ηB x = ηB x * op xbar := by
    constructor
    · intro h
      have h1 : ηB (zB * x) = ηB (x * zB) := congrArg ηB h
      rwa [map_mul, map_mul, eta_zB] at h1
    · intro h
      apply ηB_injective
      rwa [map_mul, map_mul, eta_zB]
  have e2 : x ∈ KB ↔ (ηB x).unop ∈ Jbar := by
    rw [mem_H_iff]; exact Subgroup.mem_op
  rw [Subgroup.mem_centralizer_singleton_iff, eq_comm, e, unop_comm_iff, e2, centralizer_xbar]

/-- `dB ^ 24` is `zB`, the central involution of `KB` -/
theorem dB24_eq_zB : dB ^ 24 = zB := by
  apply ηB_injective
  rw [eta_zB]
  obtain ⟨-, -, -, -, hz, -⟩ := pinned_B_max2_native_certificate_data ιB
  have hu := z_conj_u CTIB.betaS_explicit ιB ιB_beta
  rw [ηB_apply, ← hz]
  exact hu

end CFSG.LeanEval.Ore.Sporadic.Local.BA
