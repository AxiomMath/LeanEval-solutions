module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Levi

/-!
# Node `lf-C3/C3'`: bounded product decomposition of `Sp_{2n}(K)`

`Sp = d(SL_n) · (P P⁻ P P⁻ P) · P · P⁻ · P` (from `sp_bruhat` and `h(δ) = w(δ) w(-1)`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open Pointwise

variable {n : ℕ} {K : Type} [Field K]

/-- The matrix unit `E₀₀`. -/
@[expose] def e00 (hn : 0 < n) : Matrix (Fin n) (Fin n) K := Matrix.single (⟨0, hn⟩ : Fin n) ⟨0, hn⟩ 1

theorem e00_symm (hn : 0 < n) : (e00 hn : Matrix (Fin n) (Fin n) K)ᵀ = e00 hn := by
  simp [e00, Matrix.transpose_single]

theorem e00_mul (hn : 0 < n) : (e00 hn : Matrix (Fin n) (Fin n) K) * e00 hn = e00 hn := by
  simp [e00, Matrix.single_mul_single_same]

theorem sp_uE_symm (hn : 0 < n) (x : K) : ((x • e00 hn : Matrix (Fin n) (Fin n) K))ᵀ = x • e00 hn := by
  rw [transpose_smul, e00_symm]

theorem sp_diagGL_val (hn : 0 < n) (δ : Kˣ) :
    ((diagGL (⟨0, hn⟩ : Fin n) δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 + ((δ : K) - 1) • e00 hn := by
  ext i j
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [diagGL, e00, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [diagGL, e00, Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply, Ne.symm hj]
  · simp [diagGL, e00, Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply, hi]
    intro h; exact absurd h.symm hi

theorem sp_diagGL_inv_val (hn : 0 < n) (δ : Kˣ) :
    (((diagGL (⟨0, hn⟩ : Fin n) δ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 + (((δ⁻¹ : Kˣ) : K) - 1) • e00 hn := by
  have : (diagGL (⟨0, hn⟩ : Fin n) δ)⁻¹ = diagGL (⟨0, hn⟩ : Fin n) δ⁻¹ := by
    apply Units.ext; rfl
  rw [this, sp_diagGL_val]

/-- The `SL_2` identity `h(δ) = x(δ) y(-δ⁻¹) x(δ-1) y(1) x(-1)` in the long-root `SL_2`. -/
theorem sp_torus_eq (hn : 0 < n) (δ : Kˣ) :
    dSp (diagGL (⟨0, hn⟩ : Fin n) δ) =
      uSp ((δ : K) • e00 hn) (sp_uE_symm hn _) * lSp ((-((δ⁻¹ : Kˣ) : K)) • e00 hn) (sp_uE_symm hn _) *
      uSp (((δ : K) - 1) • e00 hn) (sp_uE_symm hn _) * lSp ((1 : K) • e00 hn) (sp_uE_symm hn _) *
      uSp ((-1 : K) • e00 hn) (sp_uE_symm hn _) := by
  apply mat_injective
  simp only [mat_mul, mat_uSp, mat_lSp, mat_dSp, fromBlocks_multiply]
  have hE := e00_mul (K := K) hn
  have hu : ((δ⁻¹ : Kˣ) : K) = (δ : K)⁻¹ := by simp
  rw [sp_diagGL_inv_val, ← Matrix.transpose_transpose (1 + _ • _)]
  simp only [sp_diagGL_val, sp_diagGL_inv_val, transpose_add, transpose_smul, transpose_one,
    e00_symm]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, hE, smul_smul, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, hu]
    match_scalars <;> field_simp <;> ring

/-- `d(diag(δ,1,…,1)) ∈ P P⁻ P P⁻ P`. -/
theorem sp_torus_mem (hn : 0 < n) (δ : Kˣ) :
    dSp (diagGL (⟨0, hn⟩ : Fin n) δ) ∈ Pset n K * Pmset n K * Pset n K * Pmset n K * Pset n K := by
  rw [sp_torus_eq hn δ]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨_, _, rfl⟩ ⟨_, _, rfl⟩)
    ⟨_, _, rfl⟩) ⟨_, _, rfl⟩) ⟨_, _, rfl⟩

theorem sp_dec (hn : 0 < n) (g : StatedSp n K) :
    g ∈ Set.range (leviSL n K) * (Pset n K * Pmset n K * Pset n K * Pmset n K * Pset n K) *
      Pset n K * Pmset n K * Pset n K := by
  obtain ⟨a, S₁, S₂, S₃, h₁, h₂, h₃, rfl⟩ := sp_bruhat g
  let i0 : Fin n := ⟨0, hn⟩
  let δ : Kˣ := Matrix.GeneralLinearGroup.det a
  let t : GL (Fin n) K := diagGL i0 δ
  have hdett : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = δ := det_diagGL i0 δ
  let a0 : GL (Fin n) K := a * t⁻¹
  have hdeta : ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = δ :=
    Matrix.GeneralLinearGroup.val_det_apply a
  have hdet0 : ((a0 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have h1 : ((a0 * t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
        ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det := by simp [a0]
    rw [Units.val_mul, det_mul, hdett, hdeta] at h1
    exact mul_right_cancel₀ δ.ne_zero (by rw [h1, one_mul])
  let s : Matrix.SpecialLinearGroup (Fin n) K := ⟨(a0 : Matrix (Fin n) (Fin n) K), hdet0⟩
  have hs : leviSL n K s = dSp a0 := by
    show dSp (Matrix.SpecialLinearGroup.toGL s) = dSp a0
    congr 1
    exact Units.ext rfl
  have ha : dSp a = dSp a0 * dSp t := by
    rw [← map_mul]; congr 1; simp [a0]
  rw [ha, ← hs]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨s, rfl⟩
    (sp_torus_mem hn δ)) ⟨_, _, rfl⟩) ⟨_, _, rfl⟩) ⟨_, _, rfl⟩

end NikolovSegal.Quasisimple.LargeField.C
