module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Hall
public import LeanEval.Ore.Sporadic.M3B.L3B.CentQ
public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce2B

/-!
# P11: `KerCtx` for `H0`, `ρ = rhoH0`

`K = ker ρ`, `Q = QQ`, `Z = ⟨tbw⟩`, `a = 13`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B.KerQ

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Matrix

theorem psi_eq_of_coord_eq {x y : Gmat} (h : coord 3 tbq tbw tbM x = coord 3 tbq tbw tbM y) :
    psi 3 tbq tbw x = psi 3 tbq tbw y := by
  have hD := tbCommData
  have h1 := congrArg (fun w => w ᵥ* tbM) h
  simp only [coord, Matrix.vecMul_vecMul] at h1
  rwa [Matrix.nonsing_inv_mul _ hD.isUnit_det, Matrix.vecMul_one, Matrix.vecMul_one] at h1

theorem actMat_eq_one_of_ker (k : H0) (hk : rhoH0 k = 1) :
    CommData.actMat 3 tbq tbw tbM (k : Gmat) = 1 := by
  have h : ((rhoH0 k : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      CommData.actMat 3 tbq tbw tbM (k : Gmat) := by
    rw [rhoH0_apply k k.2.1, coe_rhoL]
  rw [← h, hk]; rfl

theorem QQ_normal_H0 : (QQ.subgroupOf H0).Normal :=
  ⟨fun a ha c => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    have := tbL_conj (c : Gmat)⁻¹ (tbL.inv_mem c.2.1) _ ha
    simpa using this⟩

theorem Q_le_ker : QQ.subgroupOf H0 ≤ rhoH0.ker := by
  intro q hq
  rw [MonoidHom.mem_ker, rhoH0_apply q q.2.1]
  exact rhoL_q _ (Subgroup.mem_subgroupOf.mp hq)

theorem Z_le_Q : (Subgroup.zpowers tbw).subgroupOf H0 ≤ QQ.subgroupOf H0 := by
  intro z hz
  exact Subgroup.mem_subgroupOf.mpr
    ((Subgroup.zpowers_le.mpr tbw_mem) (Subgroup.mem_subgroupOf.mp hz))

theorem centerQ (q : H0) (hq : q ∈ QQ.subgroupOf H0)
    (hc : ∀ y ∈ QQ.subgroupOf H0, q * y = y * q) : q ∈ (Subgroup.zpowers tbw).subgroupOf H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqQ : (q : Gmat) ∈ QQ := Subgroup.mem_subgroupOf.mp hq
  have hmem : (⟨q, hqQ⟩ : Subgroup.closure (Set.range tbq)) ∈
      Subgroup.center (Subgroup.closure (Set.range tbq)) := by
    rw [Subgroup.mem_center_iff]
    intro y
    have := hc ⟨y.1, QQ_le_H0 y.2⟩ (Subgroup.mem_subgroupOf.mpr y.2)
    exact Subtype.ext (by simpa using congrArg Subtype.val this.symm)
  rw [tbCommData.center_eq] at hmem
  exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp hmem)

theorem kact (k : H0) (hk : k ∈ rhoH0.ker) (q : H0) (hq : q ∈ QQ.subgroupOf H0) :
    k * q * k⁻¹ * q⁻¹ ∈ (Subgroup.zpowers tbw).subgroupOf H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD := tbCommData
  have hqQ : (q : Gmat) ∈ QQ := Subgroup.mem_subgroupOf.mp hq
  have hkinv : k⁻¹ ∈ rhoH0.ker := (rhoH0.ker).inv_mem hk
  have hA : CommData.actMat 3 tbq tbw tbM ((k⁻¹ : H0) : Gmat) = 1 :=
    actMat_eq_one_of_ker k⁻¹ hkinv
  have hb : ∀ i, (((k⁻¹ : H0) : Gmat))⁻¹ * tbq i * ((k⁻¹ : H0) : Gmat) ∈
      Subgroup.closure (Set.range tbq) :=
    fun i => tbL_conj _ (k⁻¹).2.1 _ (tbq_mem i)
  have hc := hD.coord_conj hb hqQ
  rw [hA, Matrix.vecMul_one] at hc
  have hpsi := psi_eq_of_coord_eq hc
  have e1 : (((k⁻¹ : H0) : Gmat))⁻¹ * q * ((k⁻¹ : H0) : Gmat) = (k : Gmat) * q * (k : Gmat)⁻¹ := by
    simp
  rw [e1] at hpsi
  have hkq : (k : Gmat) * q * (k : Gmat)⁻¹ ∈ QQ := by
    have := tbL_conj _ (k⁻¹).2.1 _ hqQ
    simpa using this
  have hd : (k : Gmat) * q * (k : Gmat)⁻¹ * (q : Gmat)⁻¹ ∈ Subgroup.closure (Set.range tbq) :=
    QQ.mul_mem hkq (QQ.inv_mem hqQ)
  have hψ : (⟨_, hd⟩ : Subgroup.closure (Set.range tbq)) ∈ hD.psiHom.ker := by
    rw [MonoidHom.mem_ker, CommData.psiHom_apply]
    show Multiplicative.ofAdd _ = 1
    rw [hD.psi_mul hkq (QQ.inv_mem hqQ), hD.psi_inv hqQ, hpsi]
    simp
  rw [hD.ker_psiHom] at hψ
  exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp hψ)

/-- the `KerCtx` of `H0` for `ρ = rhoH0` -/
noncomputable def ctxH0 : KerCtx H0 where
  K := rhoH0.ker
  Q := QQ.subgroupOf H0
  Z := (Subgroup.zpowers tbw).subgroupOf H0
  a := 13
  hKn := MonoidHom.normal_ker rhoH0
  hQn := QQ_normal_H0
  hQK := Q_le_ker
  hZQ := Z_le_Q
  hZ3 := Z_props.1
  hZcent := Z_props.2
  hZQ' := centerQ
  hKact := kact
  hQcard := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ]

end CFSG.LeanEval.Ore.M3B.KerQ
