module

public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaOdd.Compound
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Matrices with an eigenbasis for distinct eigenvalues `d i`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- If `det (M - d i) = 0` for all `i` and `d` is injective, `M` has an eigenbasis: `M * P = P * diag d`
with `P` invertible. -/
theorem exists_eigbasis (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (hd : Function.Injective d)
    (hdet : ∀ i, (M - d i • (1 : Matrix (Fin n) (Fin n) K)).det = 0) :
    ∃ P : GL (Fin n) K, M * (P : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) * diagonal d := by
  have hv : ∀ i, ∃ v : Fin n → K, v ≠ 0 ∧ M *ᵥ v = d i • v := by
    intro i
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (hdet i)
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact sub_eq_zero.1 hv
  choose v hv0 hv using hv
  have hli : LinearIndependent K v := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin M) d hd v fun i => ?_
    refine ⟨?_, hv0 i⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hv i
  set P : Matrix (Fin n) (Fin n) K := Matrix.of fun r i => v i r with hP
  have hPu : IsUnit P := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hli
  refine ⟨hPu.unit, ?_⟩
  show M * P = P * diagonal d
  ext r i
  rw [Matrix.mul_diagonal]
  have := congrFun (hv i) r
  simpa [hP, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this

theorem alt_conj_antisym (S Y : Matrix (Fin n) (Fin n) K) (hY : ∀ i j, Y i j = - Y j i) (i j : Fin n) :
    (S * Y * Sᵀ) i j = - (S * Y * Sᵀ) j i := by
  have hT : Yᵀ = -Y := by ext a b; simp [hY a b]
  have : (S * Y * Sᵀ)ᵀ = -(S * Y * Sᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT]
    simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have h := congrFun (congrFun this j) i
  simpa using h

/-- eigenbasis with admissible eigenvalues ⇒ weakly regular -/
theorem weak_of_eigbasis (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (P : GL (Fin n) K)
    (hMP : M * (P : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) * diagonal d)
    (hd1 : ∀ i, d i ≠ 1) (hdd : ∀ i j, i ≠ j → d i * d j ≠ 1) : WeakReg M := by
  have hPdet : (P : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
  constructor
  · have e : (M - 1) * (P : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) * (diagonal d - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hMP, Matrix.one_mul, Matrix.mul_one]
    have h2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul] at h2
    rw [mul_comm] at h2
    have h3 : (diagonal d - 1 : Matrix (Fin n) (Fin n) K) = diagonal (fun i => d i - 1) := by
      ext a b; by_cases h : a = b <;> simp [h, Matrix.diagonal_apply, Matrix.one_apply]
    rw [h3, Matrix.det_diagonal] at h2
    have h4 : (M - 1).det = ∏ i, (d i - 1) := mul_left_cancel₀ hPdet h2
    rw [h4]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hd1 i)
  · intro hz
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    have hy' : compound2 M *ᵥ y = y := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hy
      exact sub_eq_zero.1 hy
    set Y : Matrix (Fin n) (Fin n) K := fun a b =>
      if h : a < b then y ⟨(a, b), h⟩ else if h' : b < a then - y ⟨(b, a), h'⟩ else 0 with hYdef
    have hYa : ∀ i j, Y i j = - Y j i := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [hYdef, h, not_lt.2 h.le]
      · subst h; simp [hYdef]
      · simp [hYdef, h, not_lt.2 h.le]
    have hYd : ∀ i, Y i i = 0 := by intro i; simp [hYdef]
    have hYy : ∀ p : Pair n, Y p.1.1 p.1.2 = y p := by
      rintro ⟨⟨a, b⟩, hab⟩
      simp [hYdef, hab]
    have hfix : ∀ a b, (M * Y * Mᵀ) a b = Y a b := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · have := compound2_mulVec M Y hYa hYd a b h
        have e : (fun p : Pair n => Y p.1.1 p.1.2) = y := funext hYy
        rw [e, hy'] at this
        rw [← this, ← hYy ⟨(a, b), h⟩]
      · subst h; rw [conj_alt_diag M Y hYa hYd, hYd]
      · have h1 := compound2_mulVec M Y hYa hYd b a h
        have e : (fun p : Pair n => Y p.1.1 p.1.2) = y := funext hYy
        rw [e, hy'] at h1
        rw [alt_conj_antisym M Y hYa a b, ← h1, hYa a b, ← hYy ⟨(b, a), h⟩]
    have hY2 : M * Y * Mᵀ = Y := by ext a b; exact hfix a b
    set Q : Matrix (Fin n) (Fin n) K := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hQ
    have hPQ : (P : Matrix (Fin n) (Fin n) K) * Q = 1 := by
      rw [hQ, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hQP : Q * (P : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [hQ, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hD : diagonal d = Q * M * (P : Matrix (Fin n) (Fin n) K) := by
      rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    have hDt : diagonal d = (P : Matrix (Fin n) (Fin n) K)ᵀ * Mᵀ * Qᵀ := by
      have := congrArg Matrix.transpose hD
      rw [Matrix.diagonal_transpose] at this
      rw [this, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    set Y' : Matrix (Fin n) (Fin n) K := Q * Y * Qᵀ with hY'def
    have hY'a : ∀ i j, Y' i j = - Y' j i := fun i j => alt_conj_antisym Q Y hYa i j
    have hPQT : Qᵀ * (P : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    have key : diagonal d * Y' * diagonal d = Y' := by
      calc diagonal d * Y' * diagonal d
          = (Q * M * (P : Matrix (Fin n) (Fin n) K)) * Y' *
              ((P : Matrix (Fin n) (Fin n) K)ᵀ * Mᵀ * Qᵀ) := by rw [← hD, ← hDt]
        _ = Q * M * ((P : Matrix (Fin n) (Fin n) K) * Q) * Y * (Qᵀ * (P : Matrix (Fin n) (Fin n) K)ᵀ) * Mᵀ * Qᵀ := by
            simp only [hY'def, Matrix.mul_assoc]
        _ = Q * (M * Y * Mᵀ) * Qᵀ := by
            rw [hPQ, hPQT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Y' := by rw [hY2]
    have hY'0 : Y' = 0 := by
      ext i j
      have e := congrFun (congrFun key i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
      by_cases hij : i = j
      · subst hij
        simpa [hY'def] using conj_alt_diag Q Y hYa hYd i
      · have : (d i * d j - 1) * Y' i j = 0 := by linear_combination e
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) (hdd i j hij)
        · simpa using h
    have hY0 : Y = 0 := by
      have : Y = (P : Matrix (Fin n) (Fin n) K) * Y' * (P : Matrix (Fin n) (Fin n) K)ᵀ := by
        simp only [hY'def, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin n) (Fin n) K) Q, hPQ, Matrix.one_mul]
        rw [← Matrix.transpose_mul (P : Matrix (Fin n) (Fin n) K) Q, hPQ]
        simp
      rw [this, hY'0]; simp
    apply hy0
    funext p
    rw [← hYy p, hY0]; rfl


end CFSG.LeanEval.Ore