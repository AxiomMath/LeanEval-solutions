module

public import LeanEval.Ore.Lie.GLFactor.GlueWeak
public import LeanEval.Ore.Lie.GLFactor.TransvNormal

/-!
# Glue for transvections: `1 + c·E_{0,n-1} = s · s'⁻¹` with `s`, `s'` upper regular of pattern `(a, λ, …, λ)`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {k : ℕ} {K : Type} [Field K]

/-- two upper triangular regular matrices with the same diagonal pattern are conjugate by an element of
determinant `1`. -/
theorem conj_upper_pat {a lam : K} (ha : a ≠ 0) (hl : lam ≠ 0)
    (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x))
    (B C : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (hB0 : ∀ i j : Fin (k+2), j < i → B i j = 0) (hBd : ∀ i, B i i = pat k a lam i)
    (hB2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → B i j ≠ 0)
    (hC0 : ∀ i j : Fin (k+2), j < i → C i j = 0) (hCd : ∀ i, C i i = pat k a lam i)
    (hC2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → C i j ≠ 0) :
    ∃ g₀ : Matrix.GeneralLinearGroup (Fin (k+2)) K,
      (g₀ : Matrix (Fin (k+2)) (Fin (k+2)) K) * B = C * (g₀ : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      IsSquare (g₀ : Matrix (Fin (k+2)) (Fin (k+2)) K).det := by
  have hpeel : PeelOK (pat k a lam) := pat_peel_any
  obtain ⟨vB, hvB⟩ := isCyclicVec_upper (k+1) B hB0 hB2 (by simpa [hBd] using hpeel)
  obtain ⟨vC, hvC⟩ := isCyclicVec_upper (k+1) C hC0 hC2 (by simpa [hCd] using hpeel)
  have hcp : B.charpoly = C.charpoly := by
    rw [charpoly_upper B hB0, charpoly_upper C hC0]
    exact Finset.prod_congr rfl fun i _ => by rw [hBd, hCd]
  obtain ⟨P, hP⟩ := exists_conj_of_cyclic B C vB vC hvB hvC hcp
  have hPd : (P : Matrix (Fin (k+2)) (Fin (k+2)) K).det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)
  have hP1 : (P : Matrix (Fin (k+2)) (Fin (k+2)) K) * B = C * (P : Matrix (Fin (k+2)) (Fin (k+2)) K) := by
    have h2 : ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * (P : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by
      rw [← Units.val_mul]; simp
    calc (P : Matrix (Fin (k+2)) (Fin (k+2)) K) * B
        = (P : Matrix (Fin (k+2)) (Fin (k+2)) K) * B * 1 := (Matrix.mul_one _).symm
      _ = (P : Matrix (Fin (k+2)) (Fin (k+2)) K) * B *
          (((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) * (P : Matrix (Fin (k+2)) (Fin (k+2)) K)) := by rw [h2]
      _ = ((P : Matrix (Fin (k+2)) (Fin (k+2)) K) * B * ((P⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K)) *
          (P : Matrix (Fin (k+2)) (Fin (k+2)) K) := by simp only [Matrix.mul_assoc]
      _ = C * (P : Matrix (Fin (k+2)) (Fin (k+2)) K) := by rw [← hP]
  rcases hmode with hne | ⟨_, hall⟩
  · obtain ⟨Z, hZ, hZd⟩ := ut_cent_det_pat hne C hC0 hCd (Units.mk0 ((P : Matrix (Fin (k+2)) (Fin (k+2)) K).det)⁻¹
      (inv_ne_zero hPd))
    refine ⟨Z * P, ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hP1, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
    · have hdZ : (Z : Matrix (Fin (k+2)) (Fin (k+2)) K).det = ((P : Matrix (Fin (k+2)) (Fin (k+2)) K).det)⁻¹ := by
        have := congrArg (fun u : Kˣ => (u : K)) hZd
        simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
      rw [Units.val_mul, Matrix.det_mul, hdZ, inv_mul_cancel₀ hPd]
      exact ⟨1, by simp⟩
  · exact ⟨P, hP1, hall _⟩

/-- upper regular matrix with diagonal pattern -/
@[expose] def suMat (k : ℕ) (a lam : K) : Matrix (Fin (k+2)) (Fin (k+2)) K :=
  Matrix.of fun r c => if r = c then pat k a lam r else if (c : ℕ) = r + 1 then 1 else 0

/-- `E_{0,last}` -/
@[expose] def eTop (k : ℕ) (K : Type) [Field K] : Matrix (Fin (k+2)) (Fin (k+2)) K :=
  Matrix.single (⟨0, by omega⟩ : Fin (k+2)) (⟨k + 1, by omega⟩ : Fin (k+2)) (1 : K)

theorem eTop_mul_eTop (k : ℕ) : eTop k K * eTop k K = 0 := by
  unfold eTop
  exact Matrix.single_mul_single_of_ne _ _ _ _ (by intro h; have := congrArg Fin.val h; simp at this) _

theorem single_mul_entry {m : ℕ} (i j : Fin m) (M : Matrix (Fin m) (Fin m) K) (r c : Fin m) :
    (Matrix.single i j (1 : K) * M) r c = if r = i then M j c else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases h : r = i
  · subst h
    simp
  · have h' : ¬ (i = r) := fun e => h e.symm
    simp [h, h']

theorem eTop_mul_suMat (k : ℕ) (a lam : K) : eTop k K * suMat k a lam = lam • eTop k K := by
  ext r c
  simp only [eTop]
  rw [single_mul_entry]
  have hl0 : (⟨k + 1, by omega⟩ : Fin (k+2)) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  by_cases hr : r = (⟨0, by omega⟩ : Fin (k+2))
  · subst hr
    by_cases hc : c = (⟨k + 1, by omega⟩ : Fin (k+2))
    · subst hc
      simp [suMat, pat, hl0, Matrix.single_apply]
    · have hc' : ¬ (⟨k + 1, by omega⟩ : Fin (k+2)) = c := fun e => hc e.symm
      have hc2 : ¬ (c : ℕ) = k + 1 + 1 := by have := c.isLt; omega
      simp [suMat, hc, hc', hc2, Matrix.single_apply]
  · have hr' : ¬ ((⟨0, by omega⟩ : Fin (k+2)) = r) := fun e => hr e.symm
    simp [hr, hr', show ¬ r = (0 : Fin (k+2)) from hr, show ¬ (0 : Fin (k+2)) = r from hr', Matrix.single_apply]

theorem eTop_apply (k : ℕ) (i j : Fin (k+2)) :
    eTop k K i j = if (i : ℕ) = 0 ∧ (j : ℕ) = k + 1 then 1 else 0 := by
  simp only [eTop, Matrix.single_apply]
  by_cases h : (i : ℕ) = 0 ∧ (j : ℕ) = k + 1
  · rw [if_pos h, if_pos]
    exact ⟨(Fin.ext h.1.symm), (Fin.ext h.2.symm)⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by simpa using congrArg Fin.val h1.symm, by simpa using congrArg Fin.val h2.symm⟩

theorem glue_transv {a lam : K} (ha : a ≠ 0) (hl : lam ≠ 0)
    (hmode : a ≠ lam ∨ (a = lam ∧ ∀ x : K, IsSquare x)) (ha1 : a ≠ 1) (hl1 : lam ≠ 1)
    (h2 : lam * lam ≠ 1) (h1 : a * lam ≠ 1) (hsq : IsSquare (a * lam ^ (k + 1))) (hk : 1 ≤ k) (c : K) :
    ∃ s g₀ : GL (Fin (k+2)) K, WeakReg (s : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      IsSquare ((s : Matrix (Fin (k+2)) (Fin (k+2)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (k+2)) (Fin (k+2)) K).det) ∧
      ((s * (g₀ * s * g₀⁻¹)⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) =
        1 + c • eTop k K := by
  set Su := suMat k a lam with hSu
  set S' : Matrix (Fin (k+2)) (Fin (k+2)) K := Su - (c * lam) • eTop k K with hS'
  have hSu0 : ∀ i j : Fin (k+2), j < i → Su i j = 0 := fun i j h => by
    have : i ≠ j := h.ne'
    have h' : ¬ (j : ℕ) = i + 1 := by have := Fin.lt_def.1 h; omega
    simp [hSu, suMat, this, h']
  have hSud : ∀ i, Su i i = pat k a lam i := fun i => by simp [hSu, suMat]
  have hSu2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → Su i j ≠ 0 := fun i j h => by
    have : i ≠ j := fun e => by subst e; omega
    simp [hSu, suMat, this, h.symm]
  have hE0 : ∀ i j : Fin (k+2), j < i → eTop k K i j = 0 := fun i j h => by
    rw [eTop_apply, if_neg]
    rintro ⟨h1, _⟩
    have := Fin.lt_def.1 h; omega
  have hEd : ∀ i, eTop k K i i = 0 := fun i => by
    rw [eTop_apply, if_neg]
    rintro ⟨h1, h2⟩; omega
  have hE2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → eTop k K i j = 0 := fun i j h => by
    rw [eTop_apply, if_neg]
    rintro ⟨h1, h2⟩; omega
  have hS'0 : ∀ i j : Fin (k+2), j < i → S' i j = 0 := fun i j h => by
    simp [hS', hSu0 i j h, hE0 i j h]
  have hS'd : ∀ i, S' i i = pat k a lam i := fun i => by simp [hS', hSud i, hEd i]
  have hS'2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → S' i j ≠ 0 := fun i j h => by
    simp only [hS', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hE2 i j h, mul_zero, sub_zero]
    exact hSu2 i j h
  obtain ⟨g, hg, hgd⟩ := conj_upper_pat ha hl hmode Su S' hSu0 hSud hSu2 hS'0 hS'd hS'2
  have hdetSu : Su.det = a * lam ^ (k + 1) := by
    have : Su.BlockTriangular id := fun i j h => hSu0 i j h
    rw [Matrix.det_of_upperTriangular this]
    simp only [hSud]
    exact pat_prod a lam
  have hdetS' : S'.det = a * lam ^ (k + 1) := by
    have : S'.BlockTriangular id := fun i j h => hS'0 i j h
    rw [Matrix.det_of_upperTriangular this]
    simp only [hS'd]
    exact pat_prod a lam
  have hne0 : a * lam ^ (k + 1) ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hl)
  have hSuU : IsUnit Su := (Matrix.isUnit_iff_isUnit_det Su).2 (by rw [hdetSu]; exact isUnit_iff_ne_zero.2 hne0)
  have hS'U : IsUnit S' := (Matrix.isUnit_iff_isUnit_det S').2 (by rw [hdetS']; exact isUnit_iff_ne_zero.2 hne0)
  set s : GL (Fin (k+2)) K := hSuU.unit with hs
  set s' : GL (Fin (k+2)) K := hS'U.unit with hs'
  have hgconj : g * s * g⁻¹ = s' := by
    apply Units.ext
    have hgu : ((g⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        (g : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by rw [← Units.val_mul]; simp
    have hgu' : (g : Matrix (Fin (k+2)) (Fin (k+2)) K) *
        ((g⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 := by rw [← Units.val_mul]; simp
    show (g : Matrix (Fin (k+2)) (Fin (k+2)) K) * Su * ((g⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = S'
    rw [hg, Matrix.mul_assoc, hgu', Matrix.mul_one]
  refine ⟨s, g, ?_, ?_, ?_, ?_, ?_⟩
  · exact weak_of_upper Su hSu0 (fun i => by rw [hSud]; unfold pat; split_ifs <;> assumption)
      (fun i j hij => by rw [hSud, hSud]; exact pat_pair h1 h2 i j hij)
  · rw [hgconj]
    exact weak_of_upper S' hS'0 (fun i => by rw [hS'd]; unfold pat; split_ifs <;> assumption)
      (fun i j hij => by rw [hS'd, hS'd]; exact pat_pair h1 h2 i j hij)
  · show IsSquare Su.det
    rw [hdetSu]; exact hsq
  · exact hgd
  · rw [hgconj]
    show Su * ((s'⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = 1 + c • eTop k K
    -- (1 + c E) * S' = Su
    have hEE := eTop_mul_eTop k (K := K)
    have hES := eTop_mul_suMat k a lam
    have hT : (1 + c • eTop k K) * S' = Su := by
      rw [hS', Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, hEE, hES,
        smul_zero, sub_zero, smul_smul]
      abel
    have hdetS'u : IsUnit S'.det := (Matrix.isUnit_iff_isUnit_det S').1 hS'U
    have hinv : ((s'⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = S'⁻¹ := by
      rw [Matrix.coe_units_inv]; rfl
    rw [hinv, ← hT, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetS'u, Matrix.mul_one]

end CFSG.LeanEval.Ore