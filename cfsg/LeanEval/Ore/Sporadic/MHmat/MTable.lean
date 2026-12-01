module

public import LeanEval.Ore.Sporadic.MHmat.MLift

/-!
# M H-Hmat: the action table of the lifts of the Co1 seeds, and `xdataM`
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
  CFSG.Monster.VisQuot CFSG.Monster.VisCert CFSG.LeanEval.Ore.Sporadic.Local.BA
  CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.Monster.Existence.Co1Bridge CFSG.Sporadic.SmallF2 Matrix

theorem u1_mem_Hvis : Co1Bridge.u1 ∈ Hvis :=
  Co1Bridge.closure_le_Hvis (Subgroup.subset_closure (by simp))

theorem u2_mem_Hvis : Co1Bridge.u2 ∈ Hvis :=
  Co1Bridge.closure_le_Hvis (Subgroup.subset_closure (by simp))

/-- a lift of `u1` to `Pvis` -/
@[expose] noncomputable def lift1 : Pvis := Classical.choose (exists_lift ⟨Co1Bridge.u1, u1_mem_Hvis⟩)

/-- a lift of `u2` to `Pvis` -/
@[expose] noncomputable def lift2 : Pvis := Classical.choose (exists_lift ⟨Co1Bridge.u2, u2_mem_Hvis⟩)

theorem lift1_spec : modTwoUnit lift1.1.2 = Co1Bridge.u1 :=
  Classical.choose_spec (exists_lift ⟨Co1Bridge.u1, u1_mem_Hvis⟩)

theorem lift2_spec : modTwoUnit lift2.1.2 = Co1Bridge.u2 :=
  Classical.choose_spec (exists_lift ⟨Co1Bridge.u2, u2_mem_Hvis⟩)

/-- the lifts `A′, B′` of the Co1 seeds -/
@[expose] noncomputable def gH0 : Fin 2 → HmatG :=
  ![⟨gP lift1, gP_mem lift1⟩, ⟨gP lift2, gP_mem lift2⟩]

theorem act_a (v : Fin 24 → ZMod 2) : modTwoEnd lift1.1.2 (theta v) = theta (aMat *ᵥ v) := by
  have h : (modTwoUnit lift1.1.2 : L2 →ₗ[ZMod 2] L2) = (Co1Bridge.u1 : L2 →ₗ[ZMod 2] L2) :=
    congrArg (fun x : GLV => (x : L2 →ₗ[ZMod 2] L2)) lift1_spec
  have h2 : modTwoEnd lift1.1.2 = (Co1Bridge.u1 : L2 →ₗ[ZMod 2] L2) := h
  rw [h2, ← smul_eq_apply, theta_aMat_mulVec]

theorem act_b (v : Fin 24 → ZMod 2) : modTwoEnd lift2.1.2 (theta v) = theta (bMat *ᵥ v) := by
  have h : (modTwoUnit lift2.1.2 : L2 →ₗ[ZMod 2] L2) = (Co1Bridge.u2 : L2 →ₗ[ZMod 2] L2) :=
    congrArg (fun x : GLV => (x : L2 →ₗ[ZMod 2] L2)) lift2_spec
  have h2 : modTwoEnd lift2.1.2 = (Co1Bridge.u2 : L2 →ₗ[ZMod 2] L2) := h
  rw [h2, ← smul_eq_apply, theta_bMat_mulVec]

theorem table_case (k : Fin 2) (p : Pvis) (hg : ((gH0 k : HmatG) : Gmat) = gP p)
    (M : Matrix (Fin 24) (Fin 24) (ZMod 2))
    (hact : ∀ v, modTwoEnd p.1.2 (theta v) = theta (M *ᵥ v)) (lit : List ℕ)
    (hc : ∀ j, theta (M *ᵥ Pi.single j 1) =
      ∑ k : Fin 24, (if (lit.getD j 0).testBit k then bTheta k else 0))
    (hmask : ∀ j, (iTM k j).1 = lit.getD j 0) (j : Fin 24) :
    ∃ h : (preM gH0).gH k * ((preM gH0).s j : Gmat) * ((preM gH0).gH k)⁻¹ ∈ (preM gH0).E,
      (preM gH0).ψ ⟨_, h⟩ =
        (preM gH0).ψ ((preM gH0).prodE (List.finRange 24) (bits ((iTM k j).1))) := by
  have hmem : gP p * ((sM gH0 j : QmatG) : Gmat) * (gP p)⁻¹ ∈ QmatG := by
    rw [← hg]; exact conj_mem_QmatG (gH0 k).2 (sM gH0 j).2
  have hgk : (preM gH0).gH k = gP p := hg
  have hmem' : (preM gH0).gH k * ((preM gH0).s j : Gmat) * ((preM gH0).gH k)⁻¹ ∈ (preM gH0).E := by
    rw [hgk]; exact hmem
  refine ⟨hmem', ?_⟩
  have e : (⟨(preM gH0).gH k * ((preM gH0).s j : Gmat) * ((preM gH0).gH k)⁻¹, hmem'⟩ :
      (preM gH0).E) = ⟨gP p * ((sM gH0 j : QmatG) : Gmat) * (gP p)⁻¹, hmem⟩ :=
    Subtype.ext (congrArg (fun x : Gmat => x * ((preM gH0).s j : Gmat) * x⁻¹) hgk)
  rw [e]
  apply Multiplicative.toAdd.injective
  have h1 := toAdd_psiM_conj p (sM gH0 j) hmem
  have h2 : Multiplicative.toAdd (psiM (sM gH0 j)) = bTheta j := by
    rw [psiM_sM]; rfl
  rw [h2, bTheta_apply, hact, hc] at h1
  refine h1.trans ?_
  rw [(preM gH0).psi_prodE]
  show _ = ((List.finRange 24).map fun i => if (bits (iTM k j).1 : Fin 24 → Bool) i then
    (preM gH0).b i else 0).sum
  rw [← Fin.sum_univ_def, hmask]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem MActionTable_gH0 : MActionTable gH0 := by
  intro k j
  fin_cases k
  · exact table_case 0 lift1 rfl aMat act_a a1Lit
      (fun j => theta_col aMat _ aMat_def a1Lit a1_col j) (fun j => by simp [iTM]) j
  · exact table_case 1 lift2 rfl bMat act_b a2Lit
      (fun j => theta_col bMat _ bMat_def a2Lit a2_col j) (fun j => by simp [iTM]) j

/-- **HH-3.** The `XData` of `Hmat = 2^{1+24}.Co1` with the literal tables `gTM qTM iTM iiTM`. -/
@[expose] noncomputable def xdataM0 : XData Gmat 24 2 := xdataM gH0 MActionTable_gH0

end CFSG.LeanEval.Ore.M
