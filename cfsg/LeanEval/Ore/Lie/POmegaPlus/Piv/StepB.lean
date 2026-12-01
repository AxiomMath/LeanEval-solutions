module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.StepA

/-!
# Step B: `c = 0` ⟹ conjugating by `E(e₀, w)` produces `c ≠ 0` (odd characteristic)
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem betaF_add_smul (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (a b : K) (u v : Fin n ⊕ Fin n → K) :
    betaF M (a • u + b • v) = a * betaF M u + b * betaF M v := by
  unfold betaF
  have : mk n (0 : K) 0 (a • u + b • v) = a • mk n 0 0 u + b • mk n 0 0 v := by
    rw [mk_smul, mk_smul, mk_add]; simp
  rw [this, glv_add, glv_smul, glv_smul]
  simp

theorem exists_w_ker (hn : 2 ≤ n) (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ w : Fin n ⊕ Fin n → K, StatedQuadPlus n K w = 0 ∧ w ≠ 0 ∧ betaF M w = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  set u₁ : Fin n ⊕ Fin n → K := Pi.single (.inl i) 1 with hu₁
  set u₂ : Fin n ⊕ Fin n → K := Pi.single (.inl j) 1 with hu₂
  by_cases h1 : betaF M u₁ = 0
  · refine ⟨u₁, ?_, ?_, h1⟩
    · exact quad_single_inl i
    · intro h; have := congrFun h (.inl i); simp [hu₁] at this
  · refine ⟨betaF M u₂ • u₁ + (-betaF M u₁) • u₂, ?_, ?_, ?_⟩
    · apply quad_of_inr_zero; intro l; simp [hu₁, hu₂, Pi.single_apply]
    · intro h
      have := congrFun h (.inl j)
      simp [hu₁, hu₂, Pi.single_apply, Ne.symm hij] at this
      exact h1 this
    · rw [betaF_add_smul]; ring

theorem betaF_neg (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (v : Fin n ⊕ Fin n → K) :
    betaF M (-v) = - betaF M v := by
  have := betaF_add_smul M (-1) 0 v v
  simpa using this

theorem glv_eich_e0 (w : Fin n ⊕ Fin n → K) (he : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0)
    (a b : K) (v : Fin n ⊕ Fin n → K) :
    glv (eichGL_plus (e0 n) (mk n 0 0 w) Q_e0 he) (mk n a b v) =
      mk n (a - Bp v w - StatedQuadPlus n K w * b) b (v + b • w) := by
  unfold glv
  rw [eichGL_mulVec_plus, eich_e0_mk_plus]

theorem glv_eich_e0_inv (w : Fin n ⊕ Fin n → K) (he : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0)
    (a b : K) (v : Fin n ⊕ Fin n → K) :
    glv (eichGL_plus (e0 n) (mk n 0 0 w) Q_e0 he)⁻¹ (mk n a b v) =
      mk n (a + Bp v w - StatedQuadPlus n K w * b) b (v - b • w) := by
  unfold glv
  rw [eichGL_inv_mulVec_plus]
  have : -(mk n (0 : K) 0 w) = mk n 0 0 (-w) := by rw [mk_neg]; simp
  rw [this, eich_e0_mk_plus]
  simp only [Bp_neg_right, quad_neg]
  congr 1
  · ring
  · rw [smul_neg, sub_eq_add_neg]

theorem cvec_eq_glv (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (i : Fin n ⊕ Fin n) :
    cvec M i = glv M (mk n 0 1 0) (epsP n i) := by
  rw [← mk_f0]
  exact (glv_coord M (epsP n i) (.inr 0)).symm

theorem stepB (hn : 2 ≤ n) (h2 : (2 : K) ≠ 0) (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hMi : M ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (hG : schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1)
    (hc : cvec M = 0) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K),
      ((k * M * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 ∧
      cvec (k * M * k⁻¹) ≠ 0 := by
  obtain ⟨hm, hMx⟩ := minus_struct M hMi hp hG
  obtain ⟨w, hQw, hw0, hβw⟩ := exists_w_ker hn M
  have he := Bp_e0_mk00 (n := n) (K := K) w
  set r := eichGL_plus (e0 n) (mk n 0 0 w) Q_e0 he with hr
  have hr_apply := glv_eich_e0 (n := n) (K := K) w he
  have hri_apply := glv_eich_e0_inv (n := n) (K := K) w he
  rw [← hr] at hr_apply hri_apply
  set M₁ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K := r * M * r⁻¹ with hM₁
  have hf := glv_f0 M hp
  rw [hc, hm] at hf
  simp only [hc, quad_zero_vec, neg_zero] at hf
  have hMx' : ∀ x, glv M (mk n 0 0 x) = mk n 0 (betaF M x) (-x) := by
    intro x
    rw [hMx x, hc]; simp
  have hM₁f : glv M₁ (mk n 0 1 0) = mk n 0 1 (w + w) := by
    have e1 : glv r⁻¹ (mk n 0 1 0) = mk n 0 1 (-w) := by
      rw [hri_apply]; simp [hQw]
    have e2 : mk n (0 : K) 1 (-w) = mk n 0 1 0 + mk n 0 0 (-w) := by
      rw [mk_add]; simp
    rw [hM₁, glv_mul, glv_mul, e1, e2, glv_add, hf, hMx', betaF_neg, hβw]
    have e3 : mk n (0 : K) 1 0 + mk n 0 (-0) (- -w) = mk n 0 1 w := by rw [mk_add]; simp
    rw [e3, hr_apply, Bp_self, hQw]
    simp
  have hp1 : (((r * M * r⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 := by
    rw [pivot_eq, ← hM₁, mk_f0, hM₁f, mk_inr0]
  refine ⟨r, eichGL_mem_plus _ _ _ _, hp1, ?_⟩
  intro hc0
  apply hw0
  funext i
  have := congrFun hc0 i
  rw [← hM₁, cvec_eq_glv, hM₁f, mk_eps] at this
  simp only [Pi.add_apply, Pi.zero_apply] at this
  have h2' : w i + w i = 2 * w i := by ring
  rw [h2'] at this
  exact (mul_eq_zero.1 this).resolve_left h2

end CFSG.LeanEval.Ore.Piv
