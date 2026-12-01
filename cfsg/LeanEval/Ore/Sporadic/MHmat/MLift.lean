module

public import LeanEval.Ore.Sporadic.MHmat.MAct
public import CFSG.Monster.Existence.Co1Bridge
import all CFSG.Monster.VisQuot.Simple

/-!
# M H-Hmat: lifts `A′, B′ ∈ HmatG` of the Co1 seeds and the action table `MActionTable`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.Monster.ScalarKernel
  CFSG.Monster.VisQuot CFSG.Monster.VisCert

theorem visQuotEquivHvis_mk_theta (p : Pvis) :
    ((visQuotEquivHvis (QuotientGroup.mk (⟨thetaEquiv p, thetaEquiv_mem_Gvis p⟩ : Gvis)) : Hvis) :
      GLV) = modTwoUnit p.1.2 := by
  show (OLqOpEquivHvis (visQuotEquiv (QuotientGroup.mk _)) : GLV) = _
  rw [visQuotEquiv_mk, piVis_thetaEquiv]
  rfl

/-- every element of `Hvis` is `modTwoUnit` of the lattice part of some `p ∈ Pvis` -/
theorem exists_lift (u : Hvis) : ∃ p : Pvis, modTwoUnit p.1.2 = (u : GLV) := by
  obtain ⟨c, rfl⟩ := visQuotEquivHvis.surjective u
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨p, hp⟩ := mem_Gvis.1 g.2
  refine ⟨p, ?_⟩
  have : g = ⟨thetaEquiv p, thetaEquiv_mem_Gvis p⟩ := Subtype.ext hp.symm
  rw [this]
  exact (visQuotEquivHvis_mk_theta p).symm

open CFSG.Monster.Existence.Co1Bridge CFSG.Sporadic.SmallF2 Matrix in
/-- `theta` of a vector is the corresponding combination of the basis `theta e_i` -/
theorem theta_eq_sum (w : Fin 24 → ZMod 2) : theta w = ∑ k, w k • bTheta k := by
  have h : bTheta.equivFun = theta.symm := by
    simp [bTheta]
  have := bTheta.equivFun_symm_apply w
  rw [h] at this
  simpa using this

open CFSG.Monster.Existence.Co1Bridge CFSG.Sporadic.SmallF2 Matrix in
theorem theta_col (M : Matrix (Fin 24) (Fin 24) (ZMod 2)) (R : Array ℕ) (hM : M = rowsMatrix 24 R)
    (lit : List ℕ) (h : ∀ j k : Fin 24, (R[(k : ℕ)]?.getD 0).testBit j = (lit.getD j 0).testBit k)
    (j : Fin 24) :
    theta (M *ᵥ Pi.single j 1) = ∑ k : Fin 24, (if (lit.getD j 0).testBit k then bTheta k else 0) := by
  rw [theta_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_single_one, hM]
  simp only [Matrix.col_apply, rowsMatrix_apply, toVecD]
  by_cases hk : (lit.getD j 0).testBit k = true
  · simp [hk, h j k]
  · simp [hk, h j k]

theorem a1_col : ∀ j k : Fin 24,
    (CFSG.Sporadic.Co1.Native.co1Data.rowsA[(k : ℕ)]?.getD 0).testBit j = (a1Lit.getD j 0).testBit k := by
  decide +kernel

theorem a2_col : ∀ j k : Fin 24,
    (CFSG.Sporadic.Co1.Native.co1Data.rowsB[(k : ℕ)]?.getD 0).testBit j = (a2Lit.getD j 0).testBit k := by
  decide +kernel

end CFSG.LeanEval.Ore.M
