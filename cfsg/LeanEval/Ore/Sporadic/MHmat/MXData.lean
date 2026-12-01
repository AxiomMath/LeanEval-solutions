module

public import LeanEval.Ore.Sporadic.MHmat.MGroup
public import LeanEval.Ore.Sporadic.MHmat.MSolv
public import LeanEval.Ore.Sporadic.Local.BA.Abs2

/-!
# M H-Hmat: the `XData` of `Hmat`, modulo the action table `MActionTable`

For two elements `gH 0, gH 1` of `HmatG` whose action on `Q/Z` (in the basis `theta e_i`) is given by the
literal masks `iTM`, `xdataM` is an `XData Gmat 24 2` with the literal tables
`gTM qTM iTM iiTM`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Blueprint CFSG.Monster.Existence CFSG.Monster.SpinLattice
  CFSG.Monster.Griess CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

/-- the chosen generators of `E/Z` as elements of `QmatG` -/
@[expose] noncomputable def sM (gH : Fin 2 → HmatG) (j : Fin 24) : QmatG := (preM gH).s j

theorem psiM_sM (gH : Fin 2 → HmatG) (j : Fin 24) : psiM (sM gH j) = Multiplicative.ofAdd (bTheta j) :=
  (preM gH).hs j

theorem coords_s (gH : Fin 2 → HmatG) (j : Fin 24) :
    phi0 (coordOf (rhoM (sM gH j))) = bTheta j := by
  have h2 := congrArg Multiplicative.toAdd (psiM_sM gH j)
  rw [toAdd_psiM] at h2
  exact h2

theorem hg_M' (gH : Fin 2 → HmatG) (i j : Fin 24) :
    ((sM gH i : QmatG) : Gmat) * (sM gH j : QmatG) =
      (sM gH j : QmatG) * (sM gH i : QmatG) * zb xGmat (gTM i j) := by
  have := comm_QmatG (sM gH i) (sM gH j) (gTM i j)
    (by rw [coords_s, coords_s, bL_bTheta])
  have h2 := congrArg Subtype.val this
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_zbE] at h2
  exact h2

theorem hq_M' (gH : Fin 2 → HmatG) (j : Fin 24) :
    ((sM gH j : QmatG) : Gmat) * (sM gH j : QmatG) = zb xGmat (qTM j) := by
  have := sq_QmatG (sM gH j) (qTM j) (by rw [coords_s, qL_bTheta])
  have h2 := congrArg Subtype.val this
  rw [Subgroup.coe_mul, coe_zbE] at h2
  exact h2

theorem hg_M (gH : Fin 2 → HmatG) (i j : Fin 24) :
    ((preM gH).s i : Gmat) * (preM gH).s j =
      (preM gH).s j * (preM gH).s i * zb (preM gH).z (gTM i j) := hg_M' gH i j

theorem hq_M (gH : Fin 2 → HmatG) (j : Fin 24) :
    ((preM gH).s j : Gmat) * (preM gH).s j = zb (preM gH).z (qTM j) := hq_M' gH j

/-- the action table of the generators on `Q/Z`: the `ψ`-level images are the literal masks `iTM` -/
@[expose] def MActionTable (gH : Fin 2 → HmatG) : Prop :=
  ∀ k j, ∃ h : (preM gH).gH k * ((preM gH).s j : Gmat) * ((preM gH).gH k)⁻¹ ∈ (preM gH).E,
    (preM gH).ψ ⟨_, h⟩ =
      (preM gH).ψ ((preM gH).prodE (List.finRange 24) (bits ((iTM k j).1)))

/-- the explicit-table datum for `Hmat` -/
@[expose] noncomputable def preM2 (gH : Fin 2 → HmatG) (hT : MActionTable gH) : Pre2 (preM gH) where
  g := gTM
  q := qTM
  hg := hg_M gH
  hq := hq_M gH
  A := fun k j => (iTM k j).1
  hA := hT
  hsolv := hsolv_gTM
  imgInv := iiTM
  hinv := fun k j => tab_modelM k j

/-- the `XData` of `Hmat = 2^{1+24}.Co1` with literal tables -/
@[expose] noncomputable def xdataM (gH : Fin 2 → HmatG) (hT : MActionTable gH) : XData Gmat 24 2 :=
  (preM2 gH hT).toXData

theorem xdataM_g (gH : Fin 2 → HmatG) (hT : MActionTable gH) : (xdataM gH hT).g = gTM := rfl
theorem xdataM_q (gH : Fin 2 → HmatG) (hT : MActionTable gH) : (xdataM gH hT).q = qTM := rfl
theorem xdataM_img (gH : Fin 2 → HmatG) (hT : MActionTable gH) : (xdataM gH hT).img = iTM := rfl
theorem xdataM_imgInv (gH : Fin 2 → HmatG) (hT : MActionTable gH) :
    (xdataM gH hT).imgInv = iiTM := rfl

end CFSG.LeanEval.Ore.M
