module

public import LeanEval.Ore.Lie.PSU.RankGauss.Lower

/-!
# SU_n rank induction: concrete Levi step

The antidiagonal `JnG` and `levi_eg_concrete`, the concrete Ellers–Gordeev input from the Levi subgroup.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {k : ℕ}

/-- `J_k` as a group element -/
@[expose] def JnG (k : ℕ) : GL (Fin k) K where
  val := Jn k
  inv := Jn k
  val_inv := Jn_mul_self
  inv_val := Jn_mul_self

theorem JnG_inv : (JnG k : GL (Fin k) K)⁻¹ = JnG k := rfl

theorem JnG_mul_self : (JnG k : GL (Fin k) K) * JnG k = 1 := by
  apply Units.ext; exact Jn_mul_self

theorem Jg_dI_Jg (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) :
    Jg k * dI α A β * Jg k = dI β (JnG k * A * JnG k) α := by
  apply Units.ext
  simp only [Units.val_mul, coe_Jg, coe_dI]
  exact JI_dB_JI _ _ _

/-- spectral condition transfers across conjugation by an invertible matrix -/
theorem spec_conj {a C : GL (Fin k) K} {c μ : K} (hμ : μ ≠ 0) (hcμ : c = μ⁻¹)
    (hs : ∀ w : Fin k → K, w ᵥ* (a : Matrix (Fin k) (Fin k) K) = c • w → w = 0)
    (v : Fin k → K)
    (hv : v ᵥ* ((C * a⁻¹ * C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = μ • v) : v = 0 := by
  set w := v ᵥ* (C : Matrix (Fin k) (Fin k) K) with hw
  have hCC : ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) * (C : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Units.val_mul]; simp
  have hCC' : (C : Matrix (Fin k) (Fin k) K) * ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Units.val_mul]; simp
  have haa : (a : Matrix (Fin k) (Fin k) K) * ((a⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Units.val_mul]; simp
  have haa' : ((a⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) * (a : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h1 : w ᵥ* ((a⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = μ • w := by
    have := congrArg (fun u => u ᵥ* (C : Matrix (Fin k) (Fin k) K)) hv
    simp only [Units.val_mul, Matrix.vecMul_vecMul, Matrix.mul_assoc, hCC, Matrix.mul_one,
      Matrix.smul_vecMul] at this
    simpa [hw, Matrix.vecMul_vecMul, Matrix.mul_assoc] using this
  have h2 : w ᵥ* (a : Matrix (Fin k) (Fin k) K) = c • w := by
    have := congrArg (fun u => u ᵥ* (a : Matrix (Fin k) (Fin k) K)) h1
    simp only [Matrix.vecMul_vecMul, haa', Matrix.vecMul_one, Matrix.smul_vecMul] at this
    have h3 : w = μ • (w ᵥ* (a : Matrix (Fin k) (Fin k) K)) := this
    calc w ᵥ* (a : Matrix (Fin k) (Fin k) K)
        = (c * μ) • (w ᵥ* (a : Matrix (Fin k) (Fin k) K)) := by
          rw [hcμ, inv_mul_cancel₀ hμ, one_smul]
      _ = c • (μ • (w ᵥ* (a : Matrix (Fin k) (Fin k) K))) := by rw [smul_smul]
      _ = c • w := by rw [← h3]
  have h4 := hs w h2
  have : v = w ᵥ* ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) := by
    rw [hw, Matrix.vecMul_vecMul, hCC', Matrix.vecMul_one]
  rw [this, h4]; simp

theorem det_comm_one (a b : GL (Fin k) K) :
    ((a * b * a⁻¹ * b⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K).det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  simp only [map_mul, map_inv]
  rw [mul_comm (Matrix.GeneralLinearGroup.det a) (Matrix.GeneralLinearGroup.det b)]
  simp

/-- units under `σ` -/
@[expose] def sU (σ : K →+* K) (l : Kˣ) : Kˣ := Units.map (σ : K →* K) l

theorem coe_sU (l : Kˣ) : ((sU σ l : Kˣ) : K) = σ (l : K) := rfl

theorem levi_eg_concrete [Finite K] (hσσ : ∀ x, σ (σ x) = x) {a b : GL (Fin k) K}
    (ha : a ∈ Un σ k) (hb : b ∈ Un σ k) (lam kap : Kˣ)
    (hlam : (lam : K) * (a : Matrix (Fin k) (Fin k) K).det = σ lam)
    (hkap : (kap : K) * (b : Matrix (Fin k) (Fin k) K).det = σ kap)
    (hs1 : ∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (lam : K) • v → v = 0)
    (hs2 : ∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (σ lam)⁻¹ • v → v = 0)
    (hne : (lam : K) ≠ (σ lam)⁻¹) :
    ∀ x ∈ RI σ hσσ k, ∀ z ∈ RI' σ hσσ k,
      SU3.IsCommIn (SUI σ k) (x * dI 1 (a * b * a⁻¹ * b⁻¹) 1 * z) := by
  set M : GL (Fin k) K := a * b * a⁻¹ * b⁻¹ with hM
  set β : Kˣ := (sU σ lam)⁻¹ with hβ
  set βk : Kˣ := (sU σ kap)⁻¹ with hβk
  have hβK : (β : K) = (σ (lam : K))⁻¹ := by simp [hβ, coe_sU]
  have hβkK : (βk : K) = (σ (kap : K))⁻¹ := by simp [hβk, coe_sU]
  have hMU : M ∈ Un σ k := by
    rw [hM]
    exact (Un σ k).mul_mem ((Un σ k).mul_mem ((Un σ k).mul_mem ha hb) ((Un σ k).inv_mem ha))
      ((Un σ k).inv_mem hb)
  have hσlam : σ (lam : K) ≠ 0 := (map_ne_zero σ).2 lam.ne_zero
  have hσkap : σ (kap : K) ≠ 0 := (map_ne_zero σ).2 kap.ne_zero
  -- membership in SUI
  have hh : dI lam a β ∈ SUI σ k := by
    refine ⟨dI_mem_UI hσσ lam a β hβK ha, ?_⟩
    rw [coe_dI, det_dB, hβK, hlam]
    exact mul_inv_cancel₀ hσlam
  have hl : dI 1 M 1 ∈ SUI σ k := by
    refine ⟨dI_mem_UI hσσ 1 M 1 (by simp) hMU, ?_⟩
    rw [coe_dI, det_dB, hM, det_comm_one]; simp
  have hk : dI kap b βk ∈ SUI σ k := by
    refine ⟨dI_mem_UI hσσ kap b βk hβkK hb, ?_⟩
    rw [coe_dI, det_dB, hβkK, hkap]
    exact mul_inv_cancel₀ hσkap
  have hkl : dI kap b βk * (dI lam a β)⁻¹ * (dI kap b βk)⁻¹ = (dI lam a β)⁻¹ * dI 1 M 1 := by
    rw [dI_inv, dI_inv, dI_mul, dI_mul, dI_mul, dI_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_assoc, mul_comm lam⁻¹ kap⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_one]
    · rw [hM]; group
    · rw [mul_assoc, mul_comm β⁻¹ βk⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_one]
  have hne' : (lam : K) ≠ (β : K) := by rw [hβK]; exact hne
  have hdS : (dI lam a β)⁻¹ * dI 1 M 1 ∈ SUI σ k :=
    (SUI σ k).mul_mem ((SUI σ k).inv_mem hh) hl
  have hd : Jg k * ((dI lam a β)⁻¹ * dI 1 M 1) * Jg k =
      dI β⁻¹ (JnG k * (a⁻¹ * M) * JnG k) lam⁻¹ := by
    rw [dI_inv, dI_mul, mul_one, mul_one, Jg_dI_Jg]
  have hh0 : dI β⁻¹ (JnG k * (a⁻¹ * M) * JnG k) lam⁻¹ ∈ SUI σ k := by
    rw [← hd]
    have := UI_normalizes_SUI (Jg_mem_UI (σ := σ) (k := k)) hdS
    simpa [Jg_inv] using this
  have hβinv : ((β⁻¹ : Kˣ) : K) = σ (lam : K) := by simp [hβ, coe_sU]
  have hspec : ∀ v : Fin k → K, v ᵥ* ((JnG k * (a⁻¹ * M) * JnG k : GL (Fin k) K) :
      Matrix (Fin k) (Fin k) K) = ((β⁻¹ : Kˣ) : K) • v → v = 0 := by
    intro v hv
    have hA0 : JnG k * (a⁻¹ * M) * JnG k = (JnG k * b) * a⁻¹ * (JnG k * b)⁻¹ := by
      rw [hM]
      simp only [_root_.mul_inv_rev, JnG_inv, mul_assoc]
      group
    rw [hA0, hβinv] at hv
    exact spec_conj (a := a) (C := JnG k * b) (c := (σ (lam : K))⁻¹) (μ := σ (lam : K)) hσlam
      (by simp) hs2 v hv
  have hne0 : ((β⁻¹ : Kˣ) : K) ≠ ((lam⁻¹ : Kˣ) : K) := by
    rw [hβinv]
    intro h
    apply hne
    have : (lam : K) = (σ (lam : K))⁻¹ := by
      rw [h]; simp
    exact this
  exact SU3.levi_eg (SUI σ k) (RI σ hσσ k) (RI' σ hσσ k) (RI_le_SUI hσσ) (RI'_le_SUI hσσ)
    (dI lam a β) (dI 1 M 1) (dI kap b βk) hh hk (fun x hx => hN_R hσσ hh hx) hkl
    (R_conj_surj hσσ hh hs1 hne')
    (R'_conj_surj hσσ (by rw [dI_inv, dI_mul, mul_one, mul_one, Jg_dI_Jg]) hh0 hspec hne0)

end CFSG.LeanEval.Ore.SUn
