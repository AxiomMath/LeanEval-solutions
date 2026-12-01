module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycBasic
public import LeanEval.Ore.Lie.PSL.Sourour

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem blk_mulVec {m : ℕ} (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) (s : K)
    (y : Fin m → K) :
    blk a r c D *ᵥ (Fin.cons s y : Fin (m+1) → K) =
      (Fin.cons (a * s + r ⬝ᵥ y) (fun i => c i * s + (D *ᵥ y) i) : Fin (m+1) → K) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, blk]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, blk, mul_comm]

theorem blk_diag_pow {m : ℕ} (b : K) (D : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    blk b 0 0 D ^ k = blk (b ^ k) 0 0 (D ^ k) := by
  induction k with
  | zero => simp [blk_one]
  | succ k ih =>
    rw [pow_succ, ih, blk_mul]
    refine blk_congr (by simp [pow_succ]) ?_ ?_ ?_
    · funext j; simp
    · funext i; simp
    · funext i j; simp [pow_succ]

theorem blk_diag_aeval {m : ℕ} (b : K) (D : Matrix (Fin m) (Fin m) K) (p : K[X]) :
    aeval (blk b 0 0 D) p = blk (p.eval b) 0 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, eval_add, map_add]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
  | monomial k a =>
    simp only [aeval_monomial, blk_diag_pow, eval_monomial, Algebra.algebraMap_eq_smul_one]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

theorem isCyclicVec_blk_diag {m : ℕ} (b : K) (M' : Matrix (Fin m) (Fin m) K) (v' : Fin m → K)
    (hv : IsCyclicVec M' v') (hb : M'.charpoly.eval b ≠ 0) :
    IsCyclicVec (blk b 0 0 M') (Fin.cons 1 v' : Fin (m+1) → K) := by
  intro x
  obtain ⟨P, hP⟩ := hv (fun i => x i.succ)
  set f := M'.charpoly with hf
  set p := P + C ((x 0 - P.eval b) / f.eval b) * f with hp
  refine ⟨p, ?_⟩
  have h1 : aeval M' p = aeval M' P := by
    rw [hp, map_add, map_mul, hf, Matrix.aeval_self_charpoly, mul_zero, add_zero]
  have h2 : p.eval b = x 0 := by
    rw [hp, eval_add, eval_mul, eval_C]
    field_simp
    ring
  rw [blk_diag_aeval, blk_mulVec, h1, h2, hP]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem isCyclicVec_blk_lower {m : ℕ} (b : K) (l : Fin m → K) (M' : Matrix (Fin m) (Fin m) K)
    (v' : Fin m → K) (hv : IsCyclicVec M' v') (hb : M'.charpoly.eval b ≠ 0) :
    ∃ w, IsCyclicVec (blk b 0 l M') w := by
  have hG : IsUnit ((Matrix.scalar (Fin m) b - M').det) := by
    rw [← Matrix.eval_charpoly]; exact isUnit_iff_ne_zero.2 hb
  set G := Matrix.scalar (Fin m) b - M' with hGdef
  set t : Fin m → K := G⁻¹ *ᵥ l with ht
  have hGt : G *ᵥ t = l := by
    rw [ht, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hGt' : ∀ i, b * t i - (M' *ᵥ t) i = l i := by
    intro i
    have := congrFun hGt i
    simpa [hGdef, Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_smul] using this
  let Tm : Matrix (Fin (m+1)) (Fin (m+1)) K := blk 1 0 t 1
  let Ti : Matrix (Fin (m+1)) (Fin (m+1)) K := blk 1 0 (-t) 1
  have h1 : Tm * Ti = 1 := by
    simp only [Tm, Ti]; rw [blk_mul]
    rw [← blk_one]
    refine blk_congr (by simp) ?_ ?_ ?_ <;> (funext; simp)
  have h2 : Ti * Tm = 1 := by
    simp only [Tm, Ti]; rw [blk_mul]
    rw [← blk_one]
    refine blk_congr (by simp) ?_ ?_ ?_ <;> (funext; simp)
  let T : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ := ⟨Tm, Ti, h1, h2⟩
  have key : blk b 0 l M' * Tm = Tm * blk b 0 0 M' := by
    simp only [Tm]; rw [blk_mul, blk_mul]
    refine blk_congr (by simp) ?_ ?_ ?_
    · funext j; simp
    · funext i; have := hGt' i; simp
      linear_combination -this
    · funext i j; simp
  have hM : blk b 0 l M' = (T : Matrix (Fin (m+1)) (Fin (m+1)) K) * blk b 0 0 M' *
      (↑T⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) := by
    show _ = Tm * _ * Ti
    rw [← key, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨(T : Matrix (Fin (m+1)) (Fin (m+1)) K) *ᵥ (Fin.cons 1 v' : Fin (m+1) → K), ?_⟩
  rw [hM]
  exact isCyclicVec_conj T (isCyclicVec_blk_diag b M' v' hv hb)

theorem isCyclicVec_blk_upper {m : ℕ} (b : K) (r : Fin m → K) (M' : Matrix (Fin m) (Fin m) K)
    (v' : Fin m → K) (hv : IsCyclicVec M' v') (hb : M'.charpoly.eval b ≠ 0) :
    ∃ w, IsCyclicVec (blk b r 0 M') w := by
  have hG : IsUnit ((Matrix.scalar (Fin m) b - M').det) := by
    rw [← Matrix.eval_charpoly]; exact isUnit_iff_ne_zero.2 hb
  set G := Matrix.scalar (Fin m) b - M' with hGdef
  set t : Fin m → K := -(r ᵥ* G⁻¹) with ht
  have hGt : t ᵥ* G = -r := by
    rw [ht, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
  have hGt' : ∀ j, b * t j - (t ᵥ* M') j = -r j := by
    intro j
    have := congrFun hGt j
    simpa [hGdef, Matrix.vecMul_sub, Matrix.scalar_apply, Matrix.vecMul_smul] using this
  let Tm : Matrix (Fin (m+1)) (Fin (m+1)) K := blk 1 t 0 1
  let Ti : Matrix (Fin (m+1)) (Fin (m+1)) K := blk 1 (-t) 0 1
  have h1 : Tm * Ti = 1 := by
    simp only [Tm, Ti]; rw [blk_mul]
    rw [← blk_one]
    refine blk_congr (by simp) ?_ ?_ ?_ <;> (funext; simp)
  have h2 : Ti * Tm = 1 := by
    simp only [Tm, Ti]; rw [blk_mul]
    rw [← blk_one]
    refine blk_congr (by simp) ?_ ?_ ?_ <;> (funext; simp)
  let T : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ := ⟨Tm, Ti, h1, h2⟩
  have key : blk b r 0 M' * Tm = Tm * blk b 0 0 M' := by
    simp only [Tm]; rw [blk_mul, blk_mul]
    refine blk_congr (by simp) ?_ ?_ ?_
    · funext j; have := hGt' j; simp; linear_combination this
    · funext i; simp
    · funext i j; simp
  have hM : blk b r 0 M' = (T : Matrix (Fin (m+1)) (Fin (m+1)) K) * blk b 0 0 M' *
      (↑T⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) := by
    show _ = Tm * _ * Ti
    rw [← key, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨(T : Matrix (Fin (m+1)) (Fin (m+1)) K) *ᵥ (Fin.cons 1 v' : Fin (m+1) → K), ?_⟩
  rw [hM]
  exact isCyclicVec_conj T (isCyclicVec_blk_diag b M' v' hv hb)

end CFSG.LeanEval.Ore
