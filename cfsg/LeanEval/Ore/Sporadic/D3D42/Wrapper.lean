module

public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.D3D42.Final
public import LeanEval.Ore.Sporadic.D3D42.Orig

/-!
# ³D₄(2): the certificate in the original (bridge) coordinates
-/

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem okRel : okPair relabelCode relabelInvCode = true := by decide +kernel

/-- the relabelling as a permutation. -/
noncomputable def tau : Perm (Fin 819) := mkPerm _ _ okRel

theorem tau_val (i : Fin 819) : (tau i : ℕ) = relabelL.getD i 0 := by
  have h : ∀ i < 819, pg 10 (mask 10) relabelCode i = relabelL.getD i 0 := by decide +kernel
  have e := (prep_mkPerm _ _ okRel).1 i
  show ((mkPerm relabelCode relabelInvCode okRel) i : ℕ) = _
  rw [← e]; exact h i i.2

theorem permA_val (i : Fin 819) : (permA i : ℕ) = alphaL.getD i 0 := by
  have h : ∀ i < 819, pg 10 (mask 10) data.CA i = alphaL.getD i 0 := by decide +kernel
  have e : pg 10 (mask 10) data.CA i = permA i := CFSG.LeanEval.Ore.CertKit.D3D42.hA i
  rw [← e]; exact h i i.2

theorem permB_val (i : Fin 819) : (permB i : ℕ) = betaL.getD i 0 := by
  have h : ∀ i < 819, pg 10 (mask 10) data.CB i = betaL.getD i 0 := by decide +kernel
  have e : pg 10 (mask 10) data.CB i = permB i := CFSG.LeanEval.Ore.CertKit.D3D42.hB i
  rw [← e]; exact h i i.2

theorem conjA : ∀ i < 819, relabelL.getD (AorigL.getD i 0) 0 = alphaL.getD (relabelL.getD i 0) 0 := by
  decide +kernel
theorem conjB : ∀ i < 819, relabelL.getD (BorigL.getD i 0) 0 = betaL.getD (relabelL.getD i 0) 0 := by
  decide +kernel

theorem conj_eq (A B : Perm (Fin 819)) (hA : ∀ i : Fin 819, (A i : ℕ) = AorigL.getD i 0)
    (hB : ∀ i : Fin 819, (B i : ℕ) = BorigL.getD i 0) :
    tau * A * tau⁻¹ = permA ∧ tau * B * tau⁻¹ = permB := by
  constructor
  · rw [mul_inv_eq_iff_eq_mul]
    refine Equiv.ext fun i => Fin.ext ?_
    simp only [Perm.mul_apply]
    rw [tau_val, hA, permA_val, tau_val, conjA i i.2]
  · rw [mul_inv_eq_iff_eq_mul]
    refine Equiv.ext fun i => Fin.ext ?_
    simp only [Perm.mul_apply]
    rw [tau_val, hB, permB_val, tau_val, conjB i i.2]

theorem map_closure_AB (A B : Perm (Fin 819)) (hA : ∀ i : Fin 819, (A i : ℕ) = AorigL.getD i 0)
    (hB : ∀ i : Fin 819, (B i : ℕ) = BorigL.getD i 0) :
    (Subgroup.closure {A, B}).map (MulAut.conj tau).toMonoidHom = Subgroup.closure {permA, permB} := by
  obtain ⟨h1, h2⟩ := conj_eq A B hA hB
  rw [MonoidHom.map_closure]
  congr 1
  simp [Set.image_insert_eq, h1, h2]

/-- **³D₄(2), original coordinates.** -/
theorem ore_AB (A B : Perm (Fin 819)) (hA : ∀ i : Fin 819, (A i : ℕ) = AorigL.getD i 0)
    (hB : ∀ i : Fin 819, (B i : ℕ) = BorigL.getD i 0)
    (hcard : Nat.card (Subgroup.closure {A, B}) ≤ 211341312) :
    commutatorSet (Subgroup.closure {A, B}) = Set.univ := by
  have hm := map_closure_AB A B hA hB
  let e : Subgroup.closure {A, B} ≃* Subgroup.closure {permA, permB} :=
    (MulEquiv.subgroupMap (MulAut.conj tau) _).trans (MulEquiv.subgroupCongr hm)
  have hc : Nat.card (Subgroup.closure {permA, permB}) ≤ 211341312 := by
    rw [← Nat.card_congr e.toEquiv]; exact hcard
  have hH : commutatorSet (Subgroup.closure {permA, permB}) = Set.univ := by
    rw [← Hgp_eq] at hc ⊢
    exact ore_Hgp hc
  exact CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv e hH

end CFSG.LeanEval.Ore.CertKit.D3D42
