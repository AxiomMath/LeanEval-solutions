module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Torus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Bruhat

/-!
# `GU = UH · ℓ(diag(u,1,…,1))` (Hilbert 90) (node `lfU-hilbert`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {m : ℕ}

theorem det_leviGL {ι : Type*} [Fintype ι] [DecidableEq ι] (a : GL ι F) :
    ((leviGL σ a : GL (ι ⊕ ι) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det =
      (a : Matrix ι ι F).det * (σ (a : Matrix ι ι F).det)⁻¹ := by
  have h1 : ((a : Matrix ι ι F)).det * (((a⁻¹ : GL ι F)) : Matrix ι ι F).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hne : (a : Matrix ι ι F).det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have : ((a⁻¹ : GL ι F) : Matrix ι ι F).det = ((a : Matrix ι ι F).det)⁻¹ :=
    eq_inv_of_mul_eq_one_right h1
  rw [leviGL_val, leviMat, Matrix.det_fromBlocks_zero₂₁, det_cj, this, map_inv₀]

theorem det_J {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (J : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (J_mul_J (F := F) (ι := ι))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem gu_norm_det (hσ : IsUnitaryInvolution σ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : GL (ι ⊕ ι) F} (hM : IsGU σ M) :
    σ ((M : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det) * (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 1 := by
  have h := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, det_cj] at h
  have hJ := det_J (F := F) (ι := ι)
  have : (σ (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det * (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det - 1) *
      (J : Matrix (ι ⊕ ι) (ι ⊕ ι) F).det = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · linear_combination h1
  · exact absurd h1 hJ

theorem hilbert90 (hσ : IsUnitaryInvolution σ) {d : F} (hd0 : d ≠ 0) (hd : σ d * d = 1) :
    ∃ u : Fˣ, (u : F) = d * σ u := by
  by_cases h1 : d + 1 = 0
  · obtain ⟨ω, hω0, hω⟩ := hσ.exists_traceZero
    refine ⟨Units.mk0 ω hω0, ?_⟩
    simp only [Units.val_mk0]
    have : σ ω = -ω := by linear_combination hω
    rw [this]
    linear_combination ω * h1
  · refine ⟨Units.mk0 (1 + d) (by rwa [add_comm]), ?_⟩
    simp only [Units.val_mk0, map_add, map_one]
    linear_combination (-1) * hd

theorem gu_decomp (hσ : IsUnitaryInvolution σ) (M : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) (hM : IsGU σ M) :
    ∃ (g : UH σ (Fin (m + 1))) (u : Fˣ), M = (g : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) * leviGL σ (dU u) := by
  set d := (M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F).det with hd
  have hd0 : d ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit |>.ne_zero
  have hnorm := gu_norm_det hσ hM
  obtain ⟨u, hu⟩ := hilbert90 hσ hd0 hnorm
  set L := leviGL σ (dU u : GL (Fin (m + 1)) F) with hL
  have hLU : IsGU σ L := isGU_leviGL hσ.invol _
  have hLi : IsGU σ L⁻¹ := isGU_inv hσ.invol hLU
  have hdetL : (L : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F).det =
      u * (σ u)⁻¹ := by rw [hL, det_leviGL, det_dU]
  have hσu : σ u ≠ 0 := by simp
  have hdetg : ((M * L⁻¹ : GL _ F) : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F).det = 1 := by
    have h1 : (L : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F).det *
        (((L⁻¹ : GL _ F)) : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have h2 := eq_inv_of_mul_eq_one_right h1
    rw [Units.val_mul, Matrix.det_mul, h2, hdetL, ← hd]
    have hu0 : (u : F) ≠ 0 := u.ne_zero
    field_simp
    linear_combination hu.symm
  have hg : M * L⁻¹ ∈ UH σ (Fin (m + 1)) := by
    refine (mem_UH σ).2 ⟨?_, hdetg⟩
    unfold IsGU at hM hLi
    simp only [Units.val_mul, cj_mul]
    calc _ = cj σ ((L⁻¹ : GL _ F) : Matrix _ _ F) *
          (cj σ (M : Matrix _ _ F) * J * (M : Matrix _ _ F)) * ((L⁻¹ : GL _ F) : Matrix _ _ F) := by
            simp only [Matrix.mul_assoc]
      _ = J := by rw [hM]; exact hLi
  refine ⟨⟨M * L⁻¹, hg⟩, u, ?_⟩
  show M = M * L⁻¹ * L
  simp

end NikolovSegal.Quasisimple.LargeField.U
