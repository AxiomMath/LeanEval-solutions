module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Diag
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Invol
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherBruhat

/-!
# Auxiliary lemmas for `sl_eq_prod`: Borel splitting and signed permutations
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

variable {n : ℕ} {K : Type} [Field K]

theorem borel_diag_ne (b : SL n K) (hb : b ∈ upperTriangular n K) (i : Fin n) :
    (b : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
  have h1 : (b : Matrix (Fin n) (Fin n) K).det = 1 := b.2
  rw [Matrix.det_of_upperTriangular (fun i j hij => hb i j hij)] at h1
  intro h0
  have : ∏ i, (b : Matrix (Fin n) (Fin n) K) i i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [this] at h1
  exact zero_ne_one h1

theorem borel_prod (b : SL n K) (hb : b ∈ upperTriangular n K) :
    ∏ i, ((Units.mk0 _ (borel_diag_ne b hb i) : Kˣ) : K) = 1 := by
  have h1 : (b : Matrix (Fin n) (Fin n) K).det = 1 := b.2
  rw [Matrix.det_of_upperTriangular (fun i j hij => hb i j hij)] at h1
  simpa using h1

/-- `b = u * t` with `u ∈ U₊`, `t` diagonal. -/
theorem borel_split_right (b : SL n K) (hb : b ∈ upperTriangular n K) :
    ∃ (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1), ∃ u ∈ Uplus n K, b = u * dsl a h := by
  refine ⟨fun i => Units.mk0 _ (borel_diag_ne b hb i), borel_prod b hb, b * (dsl _ (borel_prod b
      hb))⁻¹, ?_, ?_⟩
  · intro i j hij
    have hij' : ¬ (i.val + max 1 1 ≤ j.val) := hij
    show ((b * (dsl _ (borel_prod b hb))⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) i j = _
    rw [Matrix.SpecialLinearGroup.coe_mul, dsl_inv_val, Matrix.mul_diagonal]
    by_cases hji : j < i
    · rw [hb i j hji]; simp [Matrix.one_apply, ne_of_gt hji]
    · have : i = j := by
        apply Fin.ext; simp only [Fin.lt_def, not_lt] at hji; omega
      subst this
      simp [Matrix.one_apply, borel_diag_ne b hb i]
  · simp

theorem borel_split_left (b : SL n K) (hb : b ∈ upperTriangular n K) :
    ∃ (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1), ∃ u ∈ Uplus n K, b = dsl a h * u := by
  refine ⟨fun i => Units.mk0 _ (borel_diag_ne b hb i), borel_prod b hb, (dsl _ (borel_prod b hb))⁻¹
      * b, ?_, ?_⟩
  · intro i j hij
    have hij' : ¬ (i.val + max 1 1 ≤ j.val) := hij
    show (((dsl _ (borel_prod b hb))⁻¹ * b : SL n K) : Matrix (Fin n) (Fin n) K) i j = _
    rw [Matrix.SpecialLinearGroup.coe_mul, dsl_inv_val, Matrix.diagonal_mul]
    by_cases hji : j < i
    · rw [hb i j hji]; simp [Matrix.one_apply, ne_of_gt hji]
    · have : i = j := by
        apply Fin.ext; simp only [Fin.lt_def, not_lt] at hji; omega
      subst this
      simp [Matrix.one_apply, borel_diag_ne b hb i]
  · simp

theorem Wf_one_ne (σ : Equiv.Perm (Fin n)) (b : Fin n) : Wf σ (1 : Fin n → K) b ≠ 0 := by
  unfold Wf
  split_ifs <;> simp

theorem signedPerm_val (w : Equiv.Perm (Fin n)) :
    (signedPermutation n K w : Matrix (Fin n) (Fin n) K) = monM w (fun b =>
      if (w b).val = 0 then ((Equiv.Perm.sign w : ℤ) : K) else 1) := by
  ext a b
  simp only [coe_signedPermutation, signedPermMatrix, Matrix.diagonal_mul, permMatrix_apply, monM,
    Matrix.of_apply]
  by_cases h : a = w b
  · subst h; simp
  · simp [h]

theorem sign_cast_ne (w : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign w : ℤ) : K) ≠ 0 := by
  generalize Equiv.Perm.sign w = s
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

theorem signedPerm_decomp (w : Equiv.Perm (Fin n)) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin n), (∀ x, σ₁ (σ₁ x) = x) ∧ (∀ x, σ₂ (σ₂ x) = x) ∧ w = σ₁ * σ₂ ∧
      ∃ (δ : Fin n → Kˣ) (hδ : ∏ i, (δ i : K) = 1),
        signedPermutation n K w = Wsl σ₁ (1 : Fin n → K) * Wsl σ₂ (1 : Fin n → K) * dsl δ hδ := by
  obtain ⟨σ₁, σ₂, h1, h2, hw, -⟩ := twoInvol_all w
  refine ⟨σ₁, σ₂, h1, h2, hw, ?_⟩
  set hh : Fin n → K := fun b => Wf σ₁ (1 : Fin n → K) (σ₂ b) * Wf σ₂ (1 : Fin n → K) b with hhdef
  set d : Fin n → K := fun b => if (w b).val = 0 then ((Equiv.Perm.sign w : ℤ) : K) else 1 with hd
  have hhne : ∀ b, hh b ≠ 0 := fun b => mul_ne_zero (Wf_one_ne _ _) (Wf_one_ne _ _)
  have hdne : ∀ b, d b ≠ 0 := by
    intro b; simp only [hd]; split_ifs
    · exact sign_cast_ne w
    · exact one_ne_zero
  have hWW : (((Wsl σ₁ (1 : Fin n → K) * Wsl σ₂ (1 : Fin n → K) : SL n K)) : Matrix (Fin n) (Fin n)
      K) =
      monM w hh := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Wsl_val h1 (1 : Fin n → K) (fun a => one_ne_zero),
      Wsl_val h2 (1 : Fin n → K) (fun a => one_ne_zero), monM_mul, hw]
  let δ : Fin n → Kˣ := fun b => Units.mk0 (d b / hh b) (div_ne_zero (hdne b) (hhne b))
  have hmat : (signedPermutation n K w : Matrix (Fin n) (Fin n) K) =
      monM w hh * Matrix.diagonal (fun b => (δ b : K)) := by
    rw [signedPerm_val]
    ext a b
    simp only [monM, Matrix.of_apply, Matrix.mul_diagonal, δ, Units.val_mk0]
    by_cases hab : a = w b
    · simp only [hab, if_true]
      show d b = hh b * (d b / hh b)
      field_simp [hhne b]
    · simp [hab]
  have hdet : ∏ i, (δ i : K) = 1 := by
    have h1' := congrArg Matrix.det hmat
    rw [(signedPermutation n K w).2, Matrix.det_mul, ← hWW, (Wsl σ₁ 1 * Wsl σ₂ 1 : SL n K).2,
      Matrix.det_diagonal, one_mul] at h1'
    exact h1'.symm
  refine ⟨δ, hdet, ?_⟩
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, hWW, hmat]
  rfl

theorem dsl_shift (w : Equiv.Perm (Fin n)) (g : SL n K) (h : Fin n → K)
    (hg : (g : Matrix (Fin n) (Fin n) K) = monM w h) (a : Fin n → Kˣ) (ha : ∏ i, (a i : K) = 1)
    (ha' : ∏ y, ((a (w y) : Kˣ) : K) = 1) :
    dsl a ha * g = g * dsl (fun y => a (w y)) ha' := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, dsl_val, dsl_val, hg]
  ext x y
  simp only [monM, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hxy : x = w y
  · subst hxy; simp [mul_comm]
  · simp [hxy]

theorem torus_prod (α : Fin n → Kˣ) (hα : ∏ i, (α i : K) = 1) :
    ∃ c : Fin n → K, (∀ i, c i ≠ 0) ∧
      dsl α hα = (Wsl (sigA n) (fun a => -c a) * Wsl (sigA n) (1 : Fin n → K)) *
        (Wsl (sigB n) (fun a => -c a) * Wsl (sigB n) (1 : Fin n → K)) := by
  obtain ⟨c, hc, hb⟩ := torus_decomp α hα
  refine ⟨c, hc, ?_⟩
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, torus_layer (σ := sigA n) (fun a => parA_invol a) c hc,
    torus_layer (σ := sigB n) (fun a => parB_invol a) c hc, Matrix.diagonal_mul_diagonal, dsl_val]
  congr 1
  funext b
  exact hb b

theorem WW_val {σ₁ σ₂ : Equiv.Perm (Fin n)} (h1 : ∀ x, σ₁ (σ₁ x) = x) (h2 : ∀ x, σ₂ (σ₂ x) = x) :
    ((Wsl σ₁ (1 : Fin n → K) * Wsl σ₂ (1 : Fin n → K) : SL n K) : Matrix (Fin n) (Fin n) K) =
      monM (σ₁ * σ₂) (fun b => Wf σ₁ (1 : Fin n → K) (σ₂ b) * Wf σ₂ (1 : Fin n → K) b) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Wsl_val h1 (1 : Fin n → K) (fun a => one_ne_zero),
    Wsl_val h2 (1 : Fin n → K) (fun a => one_ne_zero), monM_mul]

theorem prod_comp_perm (w : Equiv.Perm (Fin n)) (a : Fin n → Kˣ) (ha : ∏ i, (a i : K) = 1) :
    ∏ y, ((a (w y) : Kˣ) : K) = 1 := by
  rw [Equiv.prod_comp w (fun y => ((a y : Kˣ) : K))]; exact ha

theorem sl_decomp (g : SL n K) :
    ∃ u₁ ∈ Uplus n K, ∃ σ₁ σ₂ : Equiv.Perm (Fin n), (∀ x, σ₁ (σ₁ x) = x) ∧ (∀ x, σ₂ (σ₂ x) = x) ∧
      ∃ u₂ ∈ Uplus n K, ∃ (α : Fin n → Kˣ) (hα : ∏ i, (α i : K) = 1),
        g = u₁ * (Wsl σ₁ (1 : Fin n → K) * Wsl σ₂ (1 : Fin n → K)) * u₂ * dsl α hα := by
  obtain ⟨w, hw⟩ := exists_mem_bruhatCell g
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := mem_bruhatCell.mp hw
  obtain ⟨a₁, h₁, u₁, hu₁, hb₁e⟩ := borel_split_right b₁ hb₁
  obtain ⟨a₂, h₂, u₂, hu₂, hb₂e⟩ := borel_split_left b₂ hb₂
  obtain ⟨σ₁, σ₂, hs₁, hs₂, hw', δ, hδ, hsp⟩ := signedPerm_decomp (K := K) w
  set M : SL n K := Wsl σ₁ (1 : Fin n → K) * Wsl σ₂ (1 : Fin n → K) with hM
  have hMv : (M : Matrix (Fin n) (Fin n) K) = monM w (fun b => Wf σ₁ (1 : Fin n → K) (σ₂ b) *
      Wf σ₂ (1 : Fin n → K) b) := by rw [hM, WW_val hs₁ hs₂, hw']
  have hshift := dsl_shift w M _ hMv a₁ h₁ (prod_comp_perm w a₁ h₁)
  -- the total torus
  have hα : ∏ i, ((a₁ (w i) * δ i * a₂ i : Kˣ) : K) = 1 := by
    simp only [Units.val_mul, Finset.prod_mul_distrib]
    rw [prod_comp_perm w a₁ h₁, hδ, h₂]; simp
  have hT : dsl (fun y => a₁ (w y)) (prod_comp_perm w a₁ h₁) * dsl δ hδ * dsl a₂ h₂ =
      dsl (fun i => a₁ (w i) * δ i * a₂ i) hα := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, dsl_val, Matrix.diagonal_mul_diagonal,
      Units.val_mul]
  refine ⟨u₁, hu₁, σ₁, σ₂, hs₁, hs₂, ?_⟩
  set T := dsl (fun i => a₁ (w i) * δ i * a₂ i) hα with hTdef
  refine ⟨T * u₂ * T⁻¹, ?_, _, hα, ?_⟩
  · have := dsl_conj_mem_Uplus _ hα u₂ hu₂
    exact this
  · rw [hb₁e, hb₂e, hsp, ← hM]
    calc u₁ * dsl a₁ h₁ * (M * dsl δ hδ) * (dsl a₂ h₂ * u₂)
        = u₁ * (dsl a₁ h₁ * M) * dsl δ hδ * dsl a₂ h₂ * u₂ := by group
      _ = u₁ * (M * dsl (fun y => a₁ (w y)) (prod_comp_perm w a₁ h₁)) * dsl δ hδ * dsl a₂ h₂ * u₂ :=
          by
          rw [hshift]
      _ = u₁ * M * (dsl (fun y => a₁ (w y)) (prod_comp_perm w a₁ h₁) * dsl δ hδ * dsl a₂ h₂) * u₂ :=
          by group
      _ = u₁ * M * T * u₂ := by rw [hT]
      _ = u₁ * M * (T * u₂ * T⁻¹) * T := by group

end NikolovSegal.Quasisimple.LargeField.A
