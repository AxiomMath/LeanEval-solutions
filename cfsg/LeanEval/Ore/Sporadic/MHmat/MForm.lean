module

public import LeanEval.Ore.Sporadic.MHmat.MTab
public import LeanEval.Ore.Sporadic.MHmat.PreM
public import CFSG.Monster.B.Short.ShortStab
public import CFSG.Monster.B.Short.ShortStab

/-!
# M H-Hmat: the tables `gTM`, `qTM` are the bilinear and quadratic form of `Λ/2Λ` in the basis `theta (e_i)`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Code CFSG.Monster.SpinLattice CFSG.Monster.VisCert
  CFSG.Monster.Existence CFSG.Monster.Existence.Co1Bridge CFSG.Sporadic.SmallF2
  CFSG.Sporadic.SmallF2.Native

theorem vecMulN_eRows : ∀ i : Fin 24, vecMulN 24 eRows (1 <<< (i : ℕ)) = eRows.getD i 0 := by
  decide +kernel

theorem bTheta_eq_dec (i : Fin 24) : bTheta i = dec (eRows.getD i 0) := by
  rw [bTheta_apply, ← toVecD_shiftLeft, theta_toVecD, vecMulN_eRows]

theorem bL_dec_dec (r s : ℕ) :
    QuadraticMap.polarBilin qL (dec r) (dec s) =
      ∑ k : Fin 24, bvec 24 s k * (popc 24 (r &&& gramRow k) : ZMod 2) := by
  have hs : dec s = ∑ k : Fin 24, bvec 24 s k • ellCls k := rfl
  rw [hs]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bL_dec, mul_comm]

theorem bL_bTheta (i j : Fin 24) :
    QuadraticMap.polarBilin qL (bTheta i) (bTheta j) = if gTM i j then 1 else 0 := by
  rw [bTheta_eq_dec, bTheta_eq_dec, bL_dec_dec]
  revert i j
  decide +kernel

theorem qL_ellCls (k : Fin 24) : qL (ellCls k) = 0 := by
  have h : ∀ k : Fin 24, ((sumTo (fun i => ellN k i * ellN k i) 24 / 8 / 2 : ℤ) : ZMod 2) = 0 := by
    decide +kernel
  rw [ellCls, qL_cls]
  have := hInt_eq_sumTo (fun i : ℕ => ellN k i) k
  rw [← ellVec_eq] at this
  rw [this]
  exact h k

/-- the `k`-th summand of `dec r` -/
@[expose] noncomputable def fvec (r : ℕ) (i : ℕ) : L2 :=
  if h : i < 24 then bvec 24 r ⟨i, h⟩ • ellCls ⟨i, h⟩ else 0

theorem dec_eq_sum_range (r : ℕ) : dec r = ∑ i ∈ Finset.range 24, fvec r i := by
  rw [dec, ← Fin.sum_univ_eq_sum_range (fun i => fvec r i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [fvec, i.2]

theorem bL_fvec (r : ℕ) (i k : ℕ) (hi : i < 24) (hk : k < 24) :
    QuadraticMap.polarBilin qL (fvec r i) (fvec r k) =
      bvec 24 r ⟨i, hi⟩ * bvec 24 r ⟨k, hk⟩ * bvec 24 (gramRow i) ⟨k, hk⟩ := by
  simp only [fvec, hi, hk, dite_true, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [bL_ellCls]
  ring

theorem qL_fvec (r : ℕ) (k : ℕ) : qL (fvec r k) = 0 := by
  unfold fvec
  split_ifs with h
  · rw [QuadraticMap.map_smul, qL_ellCls, smul_zero]
  · exact map_zero _

/-- the quadratic form on `dec r`, computed from the Gram rows -/
@[expose] def qform (r : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | K + 1 => qform r K + ∑ i ∈ Finset.range K,
      (if r.testBit i then 1 else 0) * (if r.testBit K then 1 else 0) *
        (if (gramRow i).testBit K then 1 else 0)

theorem qL_partial (r : ℕ) : ∀ K ≤ 24,
    qL (∑ i ∈ Finset.range K, fvec r i) = qform r K
  | 0, _ => by simp [qform]
  | K + 1, hK => by
    rw [Finset.sum_range_succ, CFSG.Monster.B.Short.qL_add, qL_partial r K (by omega), qL_fvec,
      add_zero, qform]
    congr 1
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiK := Finset.mem_range.1 hi
    rw [bL_fvec r i K (by omega) (by omega)]
    simp only [bvec_apply]

theorem qL_dec (r : ℕ) : qL (dec r) = qform r 24 := by
  rw [dec_eq_sum_range]; exact qL_partial r 24 le_rfl

theorem qL_bTheta (i : Fin 24) : qL (bTheta i) = if qTM i then 1 else 0 := by
  rw [bTheta_eq_dec, qL_dec]
  revert i
  decide +kernel

end CFSG.LeanEval.Ore.M
