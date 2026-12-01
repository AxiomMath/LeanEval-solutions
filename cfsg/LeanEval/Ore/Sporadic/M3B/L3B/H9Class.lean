module

public import LeanEval.Ore.Sporadic.M3B.L3B.H9ClassData
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat0
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat1
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Dat2
public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9

/-!
# Class reduction for `h9_cover_Pbar`

Every element `x ≠ 1` of order `3` of `P̄` is conjugate, by an element `Q ∈ S` of any subgroup `S`
containing `gen1, gen2, gen3`, to one of the three representatives `Wg (wRt t)`, `t < 3`.
-/

@[expose] public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.M3B

/-- The word of the class representative of type `t` (`t = 0,1,2`). -/
def wRt (t : ℕ) : List ℤ := [wR0, wR1, wR2].getD t []

/-- Packed cube `x ↦ x·x·x`. -/
def pow3C (x : ℕ) : ℕ := mm (mm x x) x

/-- Kernel check: the 58 class conjugator words evaluate to the packed matrices `CCl`. -/
theorem cc_ok : CCl.length = 58 ∧ cwl.length = 58 ∧
    ∀ k < 58, letterOk (cwl.getD k []) ∧ Wc (cwl.getD k []) = CCl.getD k 0 := by
  decide +kernel

/-- Kernel check: the three representative words evaluate to the packed matrices `RCl`. -/
theorem rc_ok : ∀ t < 3, letterOk (wRt t) ∧ Wc (wRt t) = RCl.getD t 0 := by decide +kernel

/-- Class datum for the element `n` of `P̄` (packed digits `k`, `p`, `t`): with `c = CCl k` the
packed conjugator word of class `k`, `elt n · (elt p · c) = (elt p · c) · R_t`, i.e. `x_n` is
conjugate to the representative `R_t` of its type by an element of `P̄ · ⟨c⟩`. -/
def ClsOk (n : ℕ) : Prop :=
  digit 4096 HKX n < 58 ∧ digit 4096 HPX n < 2187 ∧ digit 4096 HTPX (digit 4096 HKX n) < 3 ∧
  mm (elt n) (mm (elt (digit 4096 HPX n)) (CCl.getD (digit 4096 HKX n) 0)) =
    mm (mm (elt (digit 4096 HPX n)) (CCl.getD (digit 4096 HKX n) 0))
      (RCl.getD (digit 4096 HTPX (digit 4096 HKX n)) 0)

instance (n : ℕ) : Decidable (ClsOk n) := by unfold ClsOk; infer_instance

/-- Kernel check: every nontrivial order-3 element of `P̄` has class data. -/
theorem cls_ok : ∀ n < 2187, pow3C (elt n) = cId → n = 0 ∨ ClsOk n := by decide +kernel

/-- A subgroup containing `gen1, gen2, gen3` contains `P̄`. -/
theorem Pbar_le_of_gens (S : Subgroup GLt) (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S) :
    Pbar ≤ S := by
  apply (Subgroup.closure_le S).2
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> exact Wg_mem S h1 h2 h3 _

/-- Every nontrivial order-3 element of `P̄` is conjugate in `S` (any subgroup containing the
generators) to one of the three representatives `Wg (wRt t)`. -/
theorem pbar_conj {S : Subgroup GLt} (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S)
    (x : GLt) (hx : x ∈ Pbar) (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) :
    ∃ Q ∈ S, ∃ t < 3, x = Q * Wg (wRt t) * Q⁻¹ := by
  obtain ⟨n, hn, hxn⟩ := mem_elt_of_mem x hx
  have h3c : pow3C (elt n) = cId := by
    have : cMat ((x ^ 3 : GLt) : Mat) = pow3C (cMat (x : Mat)) := by
      rw [pow_succ, pow_two, Units.val_mul, Units.val_mul, cMat_mul, cMat_mul]; rfl
    rw [hxn] at this
    rw [← this, hx3, Units.val_one, cId_ok]
  rcases cls_ok n hn h3c with h0 | ⟨hk, hp, ht, he⟩
  · exfalso
    apply hx1
    subst h0
    apply Units.ext
    apply cMat_inj
    rw [hxn, Units.val_one, cId_ok, tree_ok.1]
  · obtain ⟨p, hpP, hpc⟩ := reach _ hp
    have hpS : p ∈ S := Pbar_le_of_gens S h1 h2 h3 hpP
    obtain ⟨hlc, hcc⟩ := cc_ok.2.2 _ hk
    obtain ⟨hlr, hrc⟩ := rc_ok _ ht
    have hcc' : cMat ((Wg (cwl.getD (digit 4096 HKX n) []) : GLt) : Mat) =
        CCl.getD (digit 4096 HKX n) 0 := by rw [cMat_Wg _ hlc, hcc]
    have hrc' : cMat ((Wg (wRt (digit 4096 HTPX (digit 4096 HKX n))) : GLt) : Mat) =
        RCl.getD (digit 4096 HTPX (digit 4096 HKX n)) 0 := by rw [cMat_Wg _ hlr, hrc]
    refine ⟨p * Wg (cwl.getD (digit 4096 HKX n) []), S.mul_mem hpS (Wg_mem S h1 h2 h3 _),
      digit 4096 HTPX (digit 4096 HKX n), ht, ?_⟩
    have hxQ : x * (p * Wg (cwl.getD (digit 4096 HKX n) [])) =
        (p * Wg (cwl.getD (digit 4096 HKX n) [])) * Wg (wRt (digit 4096 HTPX (digit 4096 HKX n))) := by
      apply Units.ext
      apply cMat_inj
      simp only [Units.val_mul, cMat_mul, hxn, hpc, hcc', hrc']
      exact he
    rw [← hxQ]
    group

end CFSG.LeanEval.Ore.M3B.N3
