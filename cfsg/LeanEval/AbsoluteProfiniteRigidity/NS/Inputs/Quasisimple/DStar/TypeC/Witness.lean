module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.WitnessCore

/-!
# `δ*`, type C: `-1` is a commutator in `Sp_{2n}(K)` (node `qs-dstar-typeC-witness`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeC

open Matrix CFSG.Assembly.LowTwoRank CFSG.Open
open scoped commutatorElement

variable {K : Type} [Field K] (n : ℕ)

/-- the `GL` element of an `SL_2` matrix acting blockwise -/
@[expose] noncomputable def glBlk (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1) :
    GL (Fin n ⊕ Fin n) K where
  val := sblk n M
  inv := sblk n (adjugate M)
  val_inv := by rw [← sblk_mul, mul_adjugate, hM, one_smul, sblk_one]
  inv_val := by rw [← sblk_mul, adjugate_mul, hM, one_smul, sblk_one]

theorem glBlk_mem (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1) :
    glBlk n M hM ∈ StatedSp n K :=
  Subgroup.subset_closure (sblk_symp n M hM)

theorem exists_sq_add_sq_neg_one [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ a b : K, a ^ 2 + b ^ 2 = -1 := by
  classical
  haveI := Fintype.ofFinite K
  have hc : ringChar K ≠ 2 := fun h => h2 (by
    have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
    exact_mod_cast this)
  have := FiniteField.odd_card_of_char_ne_two hc
  exact NikolovSegal.Quasisimple.DStar.TypeA.exists_sq_add_sq
    (by rw [Nat.card_eq_fintype_card]; exact Nat.odd_iff.2 this) (-1)

/-- (`qs-dstar-typeC-witness`) -/
theorem spWitness [Finite K] (h2 : (2 : K) ≠ 0) (hn : 1 ≤ n) :
    ∃ A B : StatedSp n K, ⁅A, B⁆ ∈ Subgroup.center (StatedSp n K) ∧
      CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K ≤
        Subgroup.zpowers ⁅A, B⁆ := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_neg_one h2
  let Mi : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]
  let Mj : Matrix (Fin 2) (Fin 2) K := !![a, b; b, -a]
  have hi : Mi.det = 1 := by simp [Mi, det_fin_two]
  have hj : Mj.det = 1 := by
    simp only [Mj, det_fin_two_of]; linear_combination -hab
  have hMM : Mi * Mj = -(Mj * Mi) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mi, Mj, Matrix.mul_apply, Fin.sum_univ_two]
  let A : StatedSp n K := ⟨glBlk n Mi hi, glBlk_mem n Mi hi⟩
  let B : StatedSp n K := ⟨glBlk n Mj hj, glBlk_mem n Mj hj⟩
  let m1 : Kˣ := -1
  have hcmem : Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) m1 ∈ StatedSp n K := by
    apply Subgroup.subset_closure
    simp only [Set.mem_setOf_eq, Matrix.GeneralLinearGroup.coe_scalar]
    have hd : (diagonal fun _ : Fin n ⊕ Fin n => (-1 : K)) = -1 := by
      ext i j; simp [diagonal_apply, one_apply]; split_ifs <;> simp
    simp [m1, hd]
  let c : StatedSp n K := ⟨_, hcmem⟩
  have hcs : c ∈ CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K := by
    rw [Subgroup.mem_subgroupOf]
    exact ⟨m1, rfl⟩
  have hcomm : ⁅A, B⁆ = c := by
    apply NikolovSegal.Quasisimple.DStar.TypeA.commutatorElement_eq_of_mul_eq
    apply Subtype.ext; apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    have hcv : (((c : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -1 := by
      change Units.val (Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) m1) = -1
      rw [Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; simp [m1, diagonal_apply, one_apply, Matrix.scalar_apply]; split_ifs <;> simp
    rw [hcv]
    change sblk n Mi * sblk n Mj = _ * (sblk n Mj * sblk n Mi)
    rw [← sblk_mul, ← sblk_mul, hMM, sblk_neg, neg_mul, Matrix.one_mul]
  have hZ := CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars_le_center (r := n) (K := K)
  refine ⟨A, B, hcomm ▸ hZ hcs, ?_⟩
  rw [hcomm]
  have hcard : Nat.card (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K) = 2 := by
    rw [CFSG.LocalAnalysis.ComponentInitial.card_spScalars_eq_gcd K hn]
    haveI := Fintype.ofFinite K
    have hc : ringChar K ≠ 2 := fun h => h2 (by
      have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
      exact_mod_cast this)
    have := FiniteField.odd_card_of_char_ne_two hc
    rw [Nat.card_eq_fintype_card]
    have h3 : 2 ∣ Fintype.card K - 1 := by omega
    exact Nat.gcd_eq_left h3
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c' : CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K := ⟨c, hcs⟩
  have hc1 : c ≠ 1 := fun h => by
    have h1 := congrArg (fun z : StatedSp n K =>
      (Units.val z.1) (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)) h
    simp only [c] at h1
    change (Matrix.scalar (Fin n ⊕ Fin n) (-1 : K)) (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩) = _ at h1
    simp [Matrix.scalar_apply, diagonal_apply] at h1
    apply h2
    linear_combination -h1
  have hc1' : c' ≠ 1 := fun h => hc1 (congrArg Subtype.val h)
  have hp2 : c' ^ 2 = 1 := by
    have := pow_card_eq_one' (G := CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K)
      (x := c')
    rwa [hcard] at this
  have hord : orderOf c' = 2 := orderOf_eq_prime hp2 hc1'
  have htop : Subgroup.zpowers c' = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hord, hcard])
  intro w hw
  have : (⟨w, hw⟩ : CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K) ∈
      Subgroup.zpowers c' := by rw [htop]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa [c'] using congrArg Subtype.val hk⟩

end NikolovSegal.Quasisimple.DStar.TypeC
