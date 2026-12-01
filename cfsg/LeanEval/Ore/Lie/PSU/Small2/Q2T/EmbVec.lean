module

public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Embed
public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Base4
public import LeanEval.Ore.Lie.PSU.RankGauss.Eigen

/-!
# Piece C3: the embedded transvection acts as `x ↦ x + h(e₀, x) e₀`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {n : ℕ} (hn : 4 ≤ n)

theorem mat_ext_mulVec {m : ℕ} {M N : Matrix (Fin m) (Fin m) K}
    (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem Pt_mulVec (x : Fin n → K) : (Pm K hn)ᵀ *ᵥ x = fun a => x (eIdx hn a) := by
  classical
  funext a
  simp [Matrix.mulVec, dotProduct, Pm, Matrix.transpose_apply]

theorem eIdx_zero : eIdx hn 0 = i0 (by omega : 3 ≤ n) := by
  apply Fin.ext; simp [eIdx, i0]

theorem eIdx_three : eIdx hn 3 = Fin.rev (i0 (by omega : 3 ≤ n)) := by
  apply Fin.ext; simp [eIdx, i0, Fin.val_rev]; omega

theorem mT_sub_one : (mT : Matrix (Fin 4) (Fin 4) K) - 1 =
    Matrix.of fun a b => if a = 0 ∧ b = 3 then 1 else 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [mT]

theorem emb_mT_mulVec (x : Fin n → K) :
    (emb hn (mT : Matrix (Fin 4) (Fin 4) K)) *ᵥ x =
      x + hf σ (ev (i0 (by omega : 3 ≤ n)) : Fin n → K) x • (ev (i0 (by omega : 3 ≤ n)) : Fin n → K) := by
  classical
  have h1 : (emb hn (mT : Matrix (Fin 4) (Fin 4) K)) *ᵥ x =
      x + Pm K hn *ᵥ (((mT : Matrix (Fin 4) (Fin 4) K) - 1) *ᵥ ((Pm K hn)ᵀ *ᵥ x)) := by
    simp only [emb, cp, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Pt_mulVec]
  funext i
  have e1 : ∀ z : Fin 4 → K, (((mT : Matrix (Fin 4) (Fin 4) K) - 1) *ᵥ z) = fun a => if a = 0 then z 3 else 0 := by
    intro z; funext a; rw [mT_sub_one]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [e1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf_single_left, ev, Matrix.mulVec, dotProduct, Pm,
    Matrix.of_apply, map_one, one_mul]
  rw [Finset.sum_eq_single 0]
  · rw [eIdx_zero, eIdx_three, Pi.single_apply]
    by_cases h : i = i0 (by omega : 3 ≤ n) <;> simp [h]
  · intro b _ hb; simp [hb]
  · simp

end CFSG.LeanEval.Ore.SUn.Q2T
