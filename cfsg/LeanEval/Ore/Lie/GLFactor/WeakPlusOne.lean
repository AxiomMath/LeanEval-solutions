module

public import LeanEval.Ore.Lie.GLFactor.CoprimeWeak
public import LeanEval.Ore.Lie.GLFactor.WeakSmallPoly
public import LeanEval.Ore.Lie.GLCore.Bridge

/-!
# `WeakReg` for cyclic `s` with `charpoly s = (X + 1) * g`, `g` coprime to its reverse

A single eigenvalue `-1` is allowed: `(-1)·(-1) = 1` would need two *distinct* indices.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K]

theorem reverse_X_add_one : (X + 1 : K[X]).reverse = X + 1 := by
  apply WF.reverse_eq_of_coeff _ _ 1 (by compute_degree!) (by compute_degree!)
  intro i hi
  interval_cases i <;> simp [coeff_X, coeff_one]

theorem plus_one_mul_eq_zero (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det) {g : K[X]}
    (hC : GLCore.IsCyc s ((X + 1) * g)) (hg : IsCoprime g g.reverse)
    (Y : Matrix (Fin n) (Fin n) K) (hY : s * Y * sᵀ = Y) : (s + 1) * Y = 0 := by
  set T : Matrix (Fin n) (Fin n) K := s⁻¹ with hTdef
  have hsT : s * T = 1 := Matrix.mul_nonsing_inv _ hs
  have hTs : T * s = 1 := Matrix.nonsing_inv_mul _ hs
  have h1 : Y * sᵀ = T * Y := by
    calc Y * sᵀ = (T * s) * (Y * sᵀ) := by rw [hTs, Matrix.one_mul]
      _ = T * (s * Y * sᵀ) := by simp only [Matrix.mul_assoc]
      _ = T * Y := by rw [hY]
  have hpow : ∀ k : ℕ, Y * (sᵀ) ^ k = T ^ k * Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Y * sᵀ ^ (k + 1) = (Y * sᵀ ^ k) * sᵀ := by rw [pow_succ, Matrix.mul_assoc]
        _ = T ^ k * (Y * sᵀ) := by rw [ih, Matrix.mul_assoc]
        _ = T ^ (k + 1) * Y := by rw [h1, ← Matrix.mul_assoc, ← pow_succ]
  set f := (X + 1) * g with hfdef
  have hfc : s.charpoly = f := hC.1
  have hf0 : aeval s f = 0 := hC.aeval_eq_zero
  have hf1 : aeval sᵀ f = 0 := by
    have := Matrix.aeval_self_charpoly sᵀ
    rwa [Matrix.charpoly_transpose, hfc] at this
  have hA : aeval T f * Y = 0 := by
    rw [← aeval_transpose_mul s T Y h1 f hpow, hf1, Matrix.mul_zero]
  have hB : aeval s f.reverse * Y = 0 := by
    rw [aeval_reverse_eq s T hsT hTs f, Matrix.mul_assoc, hA, Matrix.mul_zero]
  have hrev : f.reverse = (X + 1) * g.reverse := by
    rw [hfdef, Polynomial.reverse_mul_of_domain, reverse_X_add_one]
  obtain ⟨u, v, huv⟩ := hg
  have key : u * f + v * f.reverse = X + 1 := by
    rw [hrev, hfdef]; linear_combination (X + 1) * huv
  have := congrArg (fun p => aeval s p * Y) key
  simp only [map_add, map_mul, Matrix.add_mul, Matrix.mul_assoc, hf0, hB, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, aeval_X, map_one] at this
  rw [Matrix.add_mul, Matrix.one_mul]; simpa using this.symm

theorem aeval_mulVec_eigen (s : Matrix (Fin n) (Fin n) K) (e : Fin n → K) (he : s *ᵥ e = -e)
    (Q : K[X]) : aeval s Q *ᵥ e = Q.eval (-1) • e := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    have hk : ∀ k : ℕ, s ^ k *ᵥ e = (-1) ^ k • e := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_neg, ih, pow_succ]; simp
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, hk, eval_monomial]
    ext i; simp [mul_assoc]

theorem eigen_line (s : Matrix (Fin n) (Fin n) K) {g : K[X]}
    (hC : GLCore.IsCyc s ((X + 1) * g)) :
    ∃ e : Fin n → K, ∀ v, (s + 1) *ᵥ v = 0 → ∃ c : K, v = c • e := by
  obtain ⟨x, hx1, hx2⟩ := hC.exists_vec
  set e := aeval s g *ᵥ x with he
  have hse : s *ᵥ e = -e := by
    have h0 : aeval s ((X + 1) * g) *ᵥ x = 0 := by rw [hC.aeval_eq_zero]; simp
    rw [map_mul, ← Matrix.mulVec_mulVec] at h0
    simp only [map_add, aeval_X, map_one, Matrix.add_mulVec, Matrix.one_mulVec] at h0
    rw [← he] at h0
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨e, fun v hv => ?_⟩
  obtain ⟨P, hP⟩ := hx2 v
  have h1 : aeval s ((X + 1) * P) *ᵥ x = 0 := by
    rw [map_mul, ← Matrix.mulVec_mulVec, hP]
    simpa [Matrix.add_mulVec] using hv
  have hd := hx1 _ h1
  have hX : (X + 1 : K[X]) ≠ 0 := by
    intro h; have := congrArg (fun p => p.eval 0) h; simp at this
  obtain ⟨Q, hQ⟩ := (mul_dvd_mul_iff_left hX).1 hd
  refine ⟨Q.eval (-1), ?_⟩
  rw [← hP, hQ, mul_comm, map_mul, ← Matrix.mulVec_mulVec, ← he, aeval_mulVec_eigen s e hse]
  
theorem alt_rank_one_zero (e : Fin n → K) (Y : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ j, ∃ c : K, (fun i => Y i j) = c • e)
    (hYa : ∀ i j, Y i j = - Y j i) (hYd : ∀ i, Y i i = 0) : Y = 0 := by
  choose w hw using hcol
  have hY : ∀ i j, Y i j = w j * e i := fun i j => by
    have := congrFun (hw j) i; simpa using this
  ext i j
  by_cases he0 : e = 0
  · simp [hY, he0]
  · obtain ⟨i0, hi0⟩ : ∃ i0, e i0 ≠ 0 := by
      by_contra h; push_neg at h; exact he0 (funext h)
    have hwi0 : w i0 = 0 := by
      have := hYd i0; rw [hY] at this
      exact (mul_eq_zero.1 this).resolve_right hi0
    have hwj : ∀ j, w j = 0 := by
      intro j
      have h := hYa i0 j
      rw [hY i0 j, hY j i0, hwi0, zero_mul, neg_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hi0
    simp [hY, hwj]

theorem weak_of_cyc_plus_one (h2 : (2 : K) ≠ 0) (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det)
    {g : K[X]} (hC : GLCore.IsCyc s ((X + 1) * g)) (hg : IsCoprime g g.reverse) : WeakReg s := by
  refine weak_of_altfree s ?_ (fun Y hYa hYd hY => ?_)
  · have hrev : (g.reverse).eval 1 = g.eval 1 := by
      letI : Invertible (1 : K) := invertibleOne
      have := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) (1 : K) g
      rw [invOf_one, one_pow, mul_one] at this
      exact this
    have hg1 : g.eval 1 ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hg
      have h1 := congrArg (Polynomial.eval 1) huv
      simp [h0, hrev] at h1
    have hf1 : s.charpoly.eval 1 ≠ 0 := by
      rw [hC.1]; simp only [eval_mul, eval_add, eval_X, eval_one]
      exact mul_ne_zero (by intro h; apply h2; linear_combination h) hg1
    intro hd
    apply hf1
    have h1 : (1 - s).det = 0 := by
      have := Matrix.det_neg (s - 1)
      rw [neg_sub] at this
      rw [this, hd, mul_zero]
    rw [Matrix.eval_charpoly]
    simpa using h1
  · have h0 := plus_one_mul_eq_zero s hs hC hg Y hY
    obtain ⟨e, he⟩ := eigen_line s hC
    refine alt_rank_one_zero e Y (fun j => he _ ?_) hYa hYd
    funext i
    have := congrFun (congrFun h0 i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

end CFSG.LeanEval.Ore
