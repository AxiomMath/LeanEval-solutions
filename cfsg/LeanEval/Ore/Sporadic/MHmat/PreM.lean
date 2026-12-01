module

public import LeanEval.Ore.Sporadic.MHmat.Pre
public import CFSG.Monster.Existence.Co1Bridge

/-!
# HH-3: the abstract `Pre` datum of `Hmat` over `Λ/2Λ`

`E = Qmat`, `z = xmat`, `V = L2` with the basis `b i = theta (e_i)` of the Co1 seeds, and two elements
`gH 0, gH 1` of `HmatG`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.LeanEval.Ore.Sporadic.Local.BA
  Subgroup

/-- the basis `theta (e_i)` of `L2` -/
@[expose] noncomputable def bTheta : Module.Basis (Fin 24) (ZMod 2) L2 :=
  Module.Basis.ofEquivFun Co1Bridge.theta.symm

theorem bTheta_apply (i : Fin 24) : bTheta i = Co1Bridge.theta (Pi.single i 1) := by
  simp [bTheta]

theorem xGmat_mem : xGmat ∈ QmatG := Subgroup.mem_subgroupOf.2 xmat_mem_Qmat

theorem xGmat_mul_self : xGmat * xGmat = 1 := by
  apply Subtype.ext
  show xmat * xmat = 1
  rw [← pow_two]
  have := pow_orderOf_eq_one xmat
  rwa [orderOf_xmat] at this

theorem xGmat_ne_one : xGmat ≠ 1 := by
  intro h
  have : xmat = 1 := congrArg Subtype.val h
  have := orderOf_xmat
  rw [‹xmat = 1›, orderOf_one] at this
  omega

theorem xGmat_comm {e : Gmat} (he : e ∈ QmatG) : xGmat * e = e * xGmat := by
  have hx : xmat ∈ Gmat ⊓ Subgroup.centralizer (Qmat : Set (SpaceB ≃ₗ[ℚ] SpaceB)) := by
    rw [Existence.Gmat_inf_centralizer_Qmat]; exact Subgroup.mem_zpowers _
  have := Subgroup.mem_centralizer_iff.1 hx.2 e (Subgroup.mem_subgroupOf.1 he)
  exact Subtype.ext this.symm

theorem conj_mem_QmatG {h : Gmat} (hh : h ∈ HmatG) {e : Gmat} (he : e ∈ QmatG) :
    h * e * h⁻¹ ∈ QmatG := by
  have hH : (h : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Hmat := Subgroup.mem_subgroupOf.1 hh
  have heQ : (e : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Qmat := Subgroup.mem_subgroupOf.1 he
  have := (inferInstance : (Qmat.subgroupOf Hmat).Normal).conj_mem ⟨e, Qmat_le_Hmat heQ⟩
    (Subgroup.mem_subgroupOf.2 heQ) ⟨h, hH⟩
  exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 this)

theorem HmatG_comm_x {h : Gmat} (hh : h ∈ HmatG) : h * xGmat = xGmat * h := by
  have hH : (h : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Hmat := Subgroup.mem_subgroupOf.1 hh
  rw [← Gmat_inf_centralizer_xmat] at hH
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 hH.2)

/-- the abstract datum for `Hmat` -/
@[expose] noncomputable def preM (gH : Fin 2 → HmatG) : Pre Gmat L2 24 2 where
  E := QmatG
  ψ := psiM
  b := bTheta
  z := xGmat
  hz := xGmat_mem
  hz2 := xGmat_mul_self
  hz1 := xGmat_ne_one
  hzc := fun _ he => xGmat_comm he
  hker := fun e => psiM_eq_one e
  s := fun j => Classical.choose (psiM_surjective (Multiplicative.ofAdd (bTheta j)))
  hs := fun j => Classical.choose_spec (psiM_surjective (Multiplicative.ofAdd (bTheta j)))
  gH := fun k => (gH k : Gmat)
  hn := fun k _ he => conj_mem_QmatG (gH k).2 he
  hni := fun k e he => by
    have := conj_mem_QmatG (HmatG.inv_mem (gH k).2) he
    simpa using this
  hgz := fun k => HmatG_comm_x (gH k).2

end CFSG.LeanEval.Ore.M
