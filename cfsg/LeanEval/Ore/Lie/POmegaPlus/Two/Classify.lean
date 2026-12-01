module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Model

/-!
# Isometries of `(M₂(K), det)` are `X ↦ aXb` or `X ↦ aXᵀb`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem rank_one_of_det_zero (X : Matrix (Fin 2) (Fin 2) K) (h : X.det = 0) :
    ∃ v w : Fin 2 → K, ∀ i j, X i j = v i * w j := by
  rw [Matrix.det_fin_two] at h
  by_cases h00 : X 0 0 = 0
  · by_cases h01 : X 0 1 = 0
    · refine ⟨![0, 1], ![X 1 0, X 1 1], ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]
    · have h10 : X 1 0 = 0 := by
        have : X 0 1 * X 1 0 = 0 := by rw [h00] at h; linear_combination (-1 : K) * h
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h01
        · exact h'
      refine ⟨![1, X 1 1 / X 0 1], ![0, X 0 1], ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h01]
  · refine ⟨![1, X 1 0 / X 0 0], ![X 0 0, X 0 1], ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [h00]
    field_simp
    linear_combination h

theorem det_add_E11 (Y : Matrix (Fin 2) (Fin 2) K) :
    (Matrix.of ![![1, 0], ![0, 0]] + Y : Matrix (Fin 2) (Fin 2) K).det = Y.det + Y 1 1 := by
  simp [Matrix.det_fin_two]; ring

theorem det_add_E22 (Y : Matrix (Fin 2) (Fin 2) K) :
    (Matrix.of ![![0, 0], ![0, 1]] + Y : Matrix (Fin 2) (Fin 2) K).det = Y.det + Y 0 0 := by
  simp [Matrix.det_fin_two]; ring

/-- Matrix units. -/
@[expose] def E11 : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
@[expose] def E12 : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![0, 0]]
@[expose] def E21 : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 0], ![1, 0]]
@[expose] def E22 : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 0], ![0, 1]]

theorem eq_sum_E (X : Matrix (Fin 2) (Fin 2) K) :
    X = X 0 0 • E11 + X 0 1 • E12 + X 1 0 • E21 + X 1 1 • E22 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E12, E21, E22]

/-- A linear det-preserving map fixing `E11, E22` is diagonal or antidiagonal on `E12, E21`. -/
theorem psi_classify (Ψ : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K)
    (hadd : ∀ X Y, Ψ (X + Y) = Ψ X + Ψ Y) (hsmul : ∀ (c : K) X, Ψ (c • X) = c • Ψ X)
    (hdet : ∀ X, (Ψ X).det = X.det) (h11 : Ψ E11 = E11) (h22 : Ψ E22 = E22) :
    ∃ a b : Matrix (Fin 2) (Fin 2) K, a.det * b.det = 1 ∧
      ((∀ X, Ψ X = a * X * b) ∨ (∀ X, Ψ X = a * Xᵀ * b)) := by
  have hX22 : ∀ X, (Ψ X) 1 1 = X 1 1 := by
    intro X
    have h1 := hdet (E11 + X)
    rw [hadd, h11] at h1
    have e1 : (E11 + Ψ X).det = (Ψ X).det + (Ψ X) 1 1 := det_add_E11 _
    have e2 : (E11 + X).det = X.det + X 1 1 := det_add_E11 _
    rw [e1, e2, hdet] at h1
    linear_combination h1
  have hX11 : ∀ X, (Ψ X) 0 0 = X 0 0 := by
    intro X
    have h1 := hdet (E22 + X)
    rw [hadd, h22] at h1
    have e1 : (E22 + Ψ X).det = (Ψ X).det + (Ψ X) 0 0 := det_add_E22 _
    have e2 : (E22 + X).det = X.det + X 0 0 := det_add_E22 _
    rw [e1, e2, hdet] at h1
    linear_combination h1
  set α := (Ψ E12) 0 1
  set β := (Ψ E12) 1 0
  set γ := (Ψ E21) 0 1
  set δ := (Ψ E21) 1 0
  have a11 : (Ψ E12) 0 0 = 0 := by rw [hX11]; simp [E12]
  have a22 : (Ψ E12) 1 1 = 0 := by rw [hX22]; simp [E12]
  have b11 : (Ψ E21) 0 0 = 0 := by rw [hX11]; simp [E21]
  have b22 : (Ψ E21) 1 1 = 0 := by rw [hX22]; simp [E21]
  have hE12 : Ψ E12 = Matrix.of ![![0, α], ![β, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a11, a22, α, β]
  have hE21 : Ψ E21 = Matrix.of ![![0, γ], ![δ, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b11, b22, γ, δ]
  have d1 : α * β = 0 := by
    have := hdet E12
    rw [hE12] at this
    simp only [Matrix.det_fin_two_of, E12] at this
    linear_combination (-1 : K) * this
  have d2 : γ * δ = 0 := by
    have := hdet E21
    rw [hE21] at this
    simp only [Matrix.det_fin_two_of, E21] at this
    linear_combination (-1 : K) * this
  have d3 : (α + γ) * (β + δ) = 1 := by
    have := hdet (E12 + E21)
    have e1 : E12 + E21 = (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E12, E21]
    have e2 : Ψ E12 + Ψ E21 = (Matrix.of ![![0, α + γ], ![β + δ, 0]] : Matrix (Fin 2) (Fin 2) K) := by
      rw [hE12, hE21]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hadd, e2, e1] at this
    simp only [Matrix.det_fin_two_of] at this
    linear_combination (-1 : K) * this
  have hΨ : ∀ X, Ψ X = Matrix.of ![![X 0 0, X 0 1 * α + X 1 0 * γ], ![X 0 1 * β + X 1 0 * δ, X 1 1]] := by
    intro X
    have : Ψ X = X 0 0 • E11 + X 0 1 • Ψ E12 + X 1 0 • Ψ E21 + X 1 1 • E22 := by
      conv_lhs => rw [eq_sum_E X]
      rw [hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, h11, h22]
    rw [this, hE12, hE21]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E22]
  rcases mul_eq_zero.1 d1 with hα | hβ
  · have hγ : γ ≠ 0 := by
      intro h; rw [hα, h] at d3; simp at d3
    have hδ : δ = 0 := by
      rcases mul_eq_zero.1 d2 with h | h
      · exact absurd h hγ
      · exact h
    have hβγ : β * γ = 1 := by
      rw [hα, hδ] at d3; linear_combination d3
    refine ⟨Matrix.of ![![1, 0], ![0, β]], Matrix.of ![![1, 0], ![0, γ]], ?_, Or.inr ?_⟩
    · simp only [Matrix.det_fin_two_of]; linear_combination hβγ
    · intro X
      rw [hΨ]
      have hX : Xᵀ = !![X 0 0, X 1 0; X 0 1, X 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      conv_rhs => rw [hX]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_fin_two, hα, hδ]
      all_goals first | rfl | ring1 | (linear_combination (-(X 1 1)) * hβγ)
  · have hδ : δ ≠ 0 := by
      intro h; rw [hβ, h] at d3; simp at d3
    have hγ : γ = 0 := by
      rcases mul_eq_zero.1 d2 with h | h
      · exact h
      · exact absurd h hδ
    have hαδ : α * δ = 1 := by
      rw [hβ, hγ] at d3; linear_combination d3
    refine ⟨Matrix.of ![![1, 0], ![0, δ]], Matrix.of ![![1, 0], ![0, α]], ?_, Or.inl ?_⟩
    · simp only [Matrix.det_fin_two_of]; linear_combination hαδ
    · intro X
      rw [hΨ]
      have hX : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := Matrix.eta_fin_two X
      conv_rhs => rw [hX]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_fin_two, hβ, hγ]
      all_goals first | rfl | ring1 | (linear_combination (-(X 1 1)) * hαδ)

theorem det_E11 : (E11 : Matrix (Fin 2) (Fin 2) K).det = 0 := by
  simp [E11, Matrix.det_fin_two]

theorem det_E22 : (E22 : Matrix (Fin 2) (Fin 2) K).det = 0 := by
  simp [E22, Matrix.det_fin_two]

theorem det_E11_add_E22 : (E11 + E22 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp [E11, E22, Matrix.det_fin_two]

/-- **Classification.** An isometry of the hyperbolic 4-space acts on `M₂(K)` by
`X ↦ aXb` or `X ↦ aXᵀb` with `det a · det b = 1`. -/
theorem classify (φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)
    (hφ : ∀ v, StatedQuadPlus 2 K (φ *ᵥ v) = StatedQuadPlus 2 K v) :
    ∃ a b : Matrix (Fin 2) (Fin 2) K, a.det * b.det = 1 ∧
      ((∀ v, φ *ᵥ v = ofM (a * toM v * b)) ∨ (∀ v, φ *ᵥ v = ofM (a * (toM v)ᵀ * b))) := by
  set F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K := fun X => toM (φ *ᵥ ofM X) with hF
  have hFadd : ∀ X Y, F (X + Y) = F X + F Y := by
    intro X Y; simp [hF, ofM_add, Matrix.mulVec_add, toM_add]
  have hFsmul : ∀ (c : K) X, F (c • X) = c • F X := by
    intro c X; simp [hF, ofM_smul, Matrix.mulVec_smul, toM_smul]
  have hFdet : ∀ X, (F X).det = X.det := by
    intro X
    have := hφ (ofM X)
    rw [quad_eq_det, quad_eq_det, toM_ofM] at this
    exact this
  obtain ⟨v, w, hu⟩ := rank_one_of_det_zero (F E11) (by rw [hFdet]; exact det_E11)
  obtain ⟨v', w', hf⟩ := rank_one_of_det_zero (F E22) (by rw [hFdet]; exact det_E22)
  have hsum : (F E11 + F E22).det = 1 := by rw [← hFadd, hFdet]; exact det_E11_add_E22
  set a : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![v 0, v' 0], ![v 1, v' 1]] with ha
  set b : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![w 0, w 1], ![w' 0, w' 1]] with hb
  have hdet : a.det * b.det = 1 := by
    have e : F E11 + F E22 = Matrix.of ![![v 0 * w 0 + v' 0 * w' 0, v 0 * w 1 + v' 0 * w' 1],
        ![v 1 * w 0 + v' 1 * w' 0, v 1 * w 1 + v' 1 * w' 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hu, hf]
    rw [e] at hsum
    simp only [Matrix.det_fin_two_of, ha, hb] at hsum ⊢
    linear_combination hsum
  have hFE11 : F E11 = a * E11 * b := by
    ext i j; rw [hu i j]; fin_cases i <;> fin_cases j <;>
      simp [ha, hb, E11, Matrix.mul_apply, Fin.sum_univ_two]
  have hFE22 : F E22 = a * E22 * b := by
    ext i j; rw [hf i j]; fin_cases i <;> fin_cases j <;>
      simp [ha, hb, E22, Matrix.mul_apply, Fin.sum_univ_two]
  have hda : a.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hdb : b.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hua : IsUnit a.det := isUnit_iff_ne_zero.2 hda
  have hub : IsUnit b.det := isUnit_iff_ne_zero.2 hdb
  have hai : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul a hua
  have hia : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv a hua
  have hbi : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b hub
  have hib : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul b hub
  have hdi : a⁻¹.det * b⁻¹.det = 1 := by
    rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    simp only [Ring.inverse_eq_inv']
    rw [← mul_inv, hdet]; simp
  obtain ⟨a', b', hd', hcases⟩ := psi_classify (fun X => a⁻¹ * F X * b⁻¹)
    (by intro X Y; simp [hFadd, Matrix.mul_add, Matrix.add_mul])
    (by intro c X; simp [hFsmul])
    (by
      intro X
      rw [Matrix.det_mul, Matrix.det_mul, hFdet]
      calc a⁻¹.det * X.det * b⁻¹.det = (a⁻¹.det * b⁻¹.det) * X.det := by ring
        _ = X.det := by rw [hdi, one_mul])
    (by simp only [hFE11]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hai, Matrix.one_mul, Matrix.mul_assoc, hbi, Matrix.mul_one])
    (by simp only [hFE22]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hai, Matrix.one_mul, Matrix.mul_assoc, hbi, Matrix.mul_one])
  have hFX : ∀ X, F X = a * (a⁻¹ * F X * b⁻¹) * b := by
    intro X
    calc F X = (a * a⁻¹) * F X * (b⁻¹ * b) := by rw [hia, hib]; simp
      _ = _ := by simp [Matrix.mul_assoc]
  have hφv : ∀ v, φ *ᵥ v = ofM (F (toM v)) := by
    intro v; simp [hF, ofM_toM, toM_ofM]
  refine ⟨a * a', b' * b, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    calc a.det * a'.det * (b'.det * b.det) = (a.det * b.det) * (a'.det * b'.det) := by ring
      _ = 1 := by rw [hdet, hd', one_mul]
  · rcases hcases with h | h
    · left; intro v
      rw [hφv, hFX, h]; simp [Matrix.mul_assoc]
    · right; intro v
      rw [hφv, hFX, h]; simp [Matrix.mul_assoc]

end CFSG.LeanEval.Ore
