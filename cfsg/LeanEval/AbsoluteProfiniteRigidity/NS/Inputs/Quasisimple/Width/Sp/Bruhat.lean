module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bruhat decomposition for the Siegel parabolic (node `wSp-bruhat`)

Every element of `Sp_{2n}(K)` is `d(a) · u(S₁) · l(S₂) · u(S₃)` (any field).
Route: (1) `exists_sym_det_ne_zero`: for `C D` with `C Dᵀ` symmetric and `[Cᵀ;Dᵀ]` injective there
is a symmetric `S` with `det (D + C S) ≠ 0` (rank normal form `Matrix.exists_rank_normal_form` of `D`,
`V D U = N`, `S = U⁻ᵀ (1-N) U⁻¹`); (2) Gauss: if the block `D` of `g` is invertible then
`g = u(B D⁻¹) d(D⁻ᵀ) l(D⁻¹ C)`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

theorem cancel_assoc {m : Type*} [Fintype m] [DecidableEq m] {X Y : Matrix m m K} (h : X * Y = 1)
    (Z : Matrix m m K) : X * (Y * Z) = Z := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The idempotent `diag(1_r, 0)` of the rank normal form, as a diagonal matrix. -/
theorem normal_form_diagonal {m : Type*} [Fintype m] [DecidableEq m] {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (e : m ≃ a ⊕ b) :
    ∃ f : m → K, (∀ i, f i * f i = f i) ∧
      (fromBlocks (1 : Matrix a a K) 0 0 (0 : Matrix b b K)).submatrix e e = diagonal f := by
  refine ⟨fun i => Sum.elim (fun _ => (1 : K)) (fun _ => 0) (e i), ?_, ?_⟩
  · intro i; rcases h : e i with x | x <;> simp [h]
  · ext i j
    by_cases hij : i = j
    · subst hij
      rcases hi : e i with x | x <;> simp [hi, diagonal_apply]
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      rw [diagonal_apply_ne _ hij]
      rcases hi : e i with x | x <;> rcases hj : e j with y | y <;>
        simp_all [Matrix.one_apply]

/-- (node `wSp-bruhat-lemE`) -/
theorem exists_sym_det_ne_zero (C D : Matrix (Fin n) (Fin n) K) (h1 : C * Dᵀ = D * Cᵀ)
    (h2 : ∀ z : Fin n → K, Cᵀ.mulVec z = 0 → Dᵀ.mulVec z = 0 → z = 0) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ (D + C * S).det ≠ 0 := by
  obtain ⟨V, U, e, hV, hU, hVDU⟩ := Matrix.exists_rank_normal_form D
  obtain ⟨f, hf, hNf⟩ := normal_form_diagonal (K := K) e
  rw [hNf] at hVDU
  set N : Matrix (Fin n) (Fin n) K := diagonal f with hN
  have hNN : N * N = N := by
    rw [hN, diagonal_mul_diagonal]; congr 1; funext i; exact hf i
  have hNt : Nᵀ = N := diagonal_transpose f
  have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).1 hU
  have hVVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVd
  have hViV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVd
  have hUUi : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUd
  have hUiU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hUd
  set Vi := V⁻¹ with hVi
  set Ui := U⁻¹ with hUi
  have hViVt : Viᵀ * Vᵀ = 1 := by rw [← transpose_mul, hVVi, transpose_one]
  have hUiUt : Uiᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUUi, transpose_one]
  have hD : D = Vi * N * Ui := by
    calc D = (Vi * V) * D * (U * Ui) := by rw [hViV, hUUi]; simp
      _ = Vi * (V * D * U) * Ui := by simp only [Matrix.mul_assoc]
      _ = Vi * N * Ui := by rw [hVDU]
  have hN1 : N * (1 - N) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hNN, sub_self]
  have hN1' : (1 - N) * N = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hNN, sub_self]
  -- the matrix `C'`
  set C' : Matrix (Fin n) (Fin n) K := V * C * Uiᵀ with hC'
  have hC'N : C' * N = N * C'ᵀ := by
    have e1 : V * (C * Dᵀ) * Vᵀ = C' * N := by
      rw [hD]
      simp only [transpose_mul, transpose_transpose, hNt, hC', Matrix.mul_assoc]
      rw [hViVt, Matrix.mul_one]
    have e2 : V * (D * Cᵀ) * Vᵀ = N * C'ᵀ := by
      rw [hD]
      simp only [transpose_mul, transpose_transpose, hNt, hC', Matrix.mul_assoc, cancel_assoc hVVi]
    rw [← e1, ← e2, h1]
  refine ⟨Uiᵀ * (1 - N) * Ui, ?_, ?_⟩
  · simp [transpose_mul, transpose_sub, hNt, Matrix.mul_assoc]
  · intro hdet
    have hM : V * (D + C * (Uiᵀ * (1 - N) * Ui)) * U = N + C' * (1 - N) := by
      have e0 : V * (D + C * (Uiᵀ * (1 - N) * Ui)) * U =
          V * D * U + V * C * (Uiᵀ * (1 - N) * Ui) * U := by noncomm_ring
      have e1 : V * C * (Uiᵀ * (1 - N) * Ui) * U = (V * C * Uiᵀ) * (1 - N) * (Ui * U) := by
        simp only [Matrix.mul_assoc]
      rw [e0, e1, hUiU, Matrix.mul_one, hVDU]
    have hdetM : (N + C' * (1 - N)).det = 0 := by
      have := congrArg Matrix.det hM
      rw [det_mul, det_mul, hdet] at this
      simpa using this.symm
    have hdetT : (N + C' * (1 - N))ᵀ.det = 0 := by rw [det_transpose, hdetM]
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hMt : (N + C' * (1 - N))ᵀ = N + (1 - N) * C'ᵀ := by
      simp [transpose_add, transpose_mul, transpose_sub, hNt]
    rw [hMt] at hz
    have hNz : N *ᵥ z = 0 := by
      calc N *ᵥ z = (N * (N + (1 - N) * C'ᵀ)) *ᵥ z := by
            rw [Matrix.mul_add, hNN, ← Matrix.mul_assoc, hN1, Matrix.zero_mul, add_zero]
        _ = N *ᵥ ((N + (1 - N) * C'ᵀ) *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    have h3 : ((1 - N) * C'ᵀ) *ᵥ z = 0 := by
      have := Matrix.add_mulVec N ((1 - N) * C'ᵀ) z
      rw [hz, hNz, zero_add] at this
      exact this.symm
    have h4 : C'ᵀ *ᵥ z = 0 := by
      have e : C'ᵀ = N * C'ᵀ + (1 - N) * C'ᵀ := by rw [← Matrix.add_mul]; simp
      rw [e, Matrix.add_mulVec, h3, add_zero, ← hC'N, ← Matrix.mulVec_mulVec, hNz,
        Matrix.mulVec_zero]
    have hCt : C'ᵀ = Ui * (Cᵀ * Vᵀ) := by
      simp [hC', transpose_mul, Matrix.mul_assoc]
    have h5 : Cᵀ *ᵥ (Vᵀ *ᵥ z) = 0 := by
      have : Cᵀ *ᵥ (Vᵀ *ᵥ z) = (U * C'ᵀ) *ᵥ z := by
        rw [hCt, cancel_assoc hUUi, Matrix.mulVec_mulVec]
      rw [this, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]
    have hDt : Dᵀ = Uiᵀ * N * Viᵀ := by
      rw [hD]; simp [transpose_mul, hNt, Matrix.mul_assoc]
    have h6 : Dᵀ *ᵥ (Vᵀ *ᵥ z) = 0 := by
      have : Dᵀ * Vᵀ = Uiᵀ * N := by
        rw [hDt]; simp only [Matrix.mul_assoc]; rw [hViVt, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec, hNz, Matrix.mulVec_zero]
    have h7 := h2 _ h5 h6
    apply hz0
    calc z = (Viᵀ * Vᵀ) *ᵥ z := by rw [hViVt, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h7, Matrix.mulVec_zero]



/-- (node `wSp-bruhat-gauss`) -/
theorem sp_gauss (g : StatedSp n K) (hD : (mat g).toBlocks₂₂.det ≠ 0) :
    ∃ (a : GL (Fin n) K) (S₁ S₂ : Matrix (Fin n) (Fin n) K) (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂),
      g = uSp S₁ h₁ * dSp a * lSp S₂ h₂ := by
  set A := (mat g).toBlocks₁₁
  set B := (mat g).toBlocks₁₂
  set C := (mat g).toBlocks₂₁
  set D := (mat g).toBlocks₂₂ with hDdef
  have hg : mat g = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sympM_blocks A B C D (hg ▸ isSympM_mat g)
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have hDDi : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDu
  have hDiD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  have hDtDit : Dᵀ * (D⁻¹)ᵀ = 1 := by rw [← transpose_mul, hDiD, transpose_one]
  have hDitDt : (D⁻¹)ᵀ * Dᵀ = 1 := by rw [← transpose_mul, hDDi, transpose_one]
  -- key identities
  have k1 : (D⁻¹)ᵀ * Bᵀ = B * D⁻¹ := by
    calc (D⁻¹)ᵀ * Bᵀ = (D⁻¹)ᵀ * (Bᵀ * (D * D⁻¹)) := by rw [hDDi, Matrix.mul_one]
      _ = (D⁻¹)ᵀ * (Bᵀ * D) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (D⁻¹)ᵀ * (Dᵀ * B) * D⁻¹ := by rw [r2]
      _ = ((D⁻¹)ᵀ * Dᵀ) * B * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * D⁻¹ := by rw [hDitDt, Matrix.one_mul]
  have k2 : Cᵀ * (D⁻¹)ᵀ = D⁻¹ * C := by
    calc Cᵀ * (D⁻¹)ᵀ = (D⁻¹ * D) * Cᵀ * (D⁻¹)ᵀ := by rw [hDiD, Matrix.one_mul]
      _ = D⁻¹ * (D * Cᵀ) * (D⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (C * Dᵀ) * (D⁻¹)ᵀ := by rw [r5]
      _ = D⁻¹ * C * (Dᵀ * (D⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * C := by rw [hDtDit, Matrix.mul_one]
  have r3t : Dᵀ * A = 1 + Bᵀ * C := by
    have := congrArg transpose r3
    simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] at this
    exact sub_eq_iff_eq_add.mp this
  have k3 : A = (D⁻¹)ᵀ + B * D⁻¹ * C := by
    calc A = ((D⁻¹)ᵀ * Dᵀ) * A := by rw [hDitDt, Matrix.one_mul]
      _ = (D⁻¹)ᵀ * (1 + Bᵀ * C) := by rw [Matrix.mul_assoc, r3t]
      _ = (D⁻¹)ᵀ + ((D⁻¹)ᵀ * Bᵀ) * C := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [k1]
  let a : GL (Fin n) K := ⟨(D⁻¹)ᵀ, Dᵀ, hDitDt, hDtDit⟩
  have hS1 : (B * D⁻¹)ᵀ = B * D⁻¹ := by rw [transpose_mul, ← k1]
  have hS2 : (D⁻¹ * C)ᵀ = D⁻¹ * C := by rw [transpose_mul, k2]
  refine ⟨a, B * D⁻¹, D⁻¹ * C, hS1, hS2, ?_⟩
  apply mat_injective
  have ha : ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (D⁻¹)ᵀ := rfl
  have hai : (((a⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) = Dᵀ := rfl
  rw [hg, mat_mul, mat_mul, mat_uSp, mat_dSp, mat_lSp, ha, hai, transpose_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_one]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [k3]
    simp only [Matrix.mul_assoc, cancel_assoc hDiD]
  · simp only [Matrix.mul_assoc, hDiD, Matrix.mul_one]
  · rw [cancel_assoc hDDi]
  · rfl

theorem dSp_mul_uSp' (a : GL (Fin n) K) {S' S₁ : Matrix (Fin n) (Fin n) K} (hS' : S'ᵀ = S')
    (hS₁ : S₁ᵀ = S₁) (h : S₁ = (a : Matrix (Fin n) (Fin n) K) * S' * (a : Matrix (Fin n) (Fin n) K)ᵀ) :
    dSp a * uSp S' hS' = uSp S₁ hS₁ * dSp a := by
  subst h
  exact dSp_mul_uSp S' a hS'

/-- (node `wSp-bruhat`) -/
theorem sp_bruhat (g : StatedSp n K) :
    ∃ (a : GL (Fin n) K) (S₁ S₂ S₃ : Matrix (Fin n) (Fin n) K) (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂)
      (h₃ : S₃ᵀ = S₃), g = dSp a * uSp S₁ h₁ * lSp S₂ h₂ * uSp S₃ h₃ := by
  set A := (mat g).toBlocks₁₁
  set B := (mat g).toBlocks₁₂
  set C := (mat g).toBlocks₂₁
  set D := (mat g).toBlocks₂₂ with hDdef
  have hg : mat g = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sympM_blocks A B C D (hg ▸ isSympM_mat g)
  obtain ⟨S, hS, hdet⟩ := exists_sym_det_ne_zero C D r5 (by
    intro z hCz hDz
    calc z = (A * Dᵀ - B * Cᵀ) *ᵥ z := by rw [r6, Matrix.one_mulVec]
      _ = 0 := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCz, hDz]
        simp)
  have hD' : (mat (g * uSp S hS)).toBlocks₂₂.det ≠ 0 := by
    rw [mat_mul, hg, mat_uSp, fromBlocks_multiply]
    simpa [add_comm] using hdet
  obtain ⟨a, S₁, S₂, h₁, h₂, hg'⟩ := sp_gauss (g * uSp S hS) hD'
  have hgg : g = uSp S₁ h₁ * dSp a * lSp S₂ h₂ * uSp (-S) (by rw [transpose_neg, hS]) := by
    rw [← uSp_inv S hS, ← hg']; simp
  set S' : Matrix (Fin n) (Fin n) K :=
    ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * S₁ *
      ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ with hS'
  have hS'sym : S'ᵀ = S' := by
    rw [hS', transpose_mul, transpose_mul, transpose_transpose, h₁, Matrix.mul_assoc]
  have hrel : S₁ = (a : Matrix (Fin n) (Fin n) K) * S' * (a : Matrix (Fin n) (Fin n) K)ᵀ := by
    have e1 := GL_mul_inv a
    have e2 : ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
        (a : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
      rw [← transpose_mul, e1, transpose_one]
    rw [hS']; simp only [Matrix.mul_assoc, cancel_assoc e1, e2, Matrix.mul_one]
  refine ⟨a, S', S₂, -S, hS'sym, h₂, by rw [transpose_neg, hS], ?_⟩
  rw [hgg, dSp_mul_uSp' a hS'sym h₁ hrel]

end NikolovSegal.Quasisimple.Width.Sp
