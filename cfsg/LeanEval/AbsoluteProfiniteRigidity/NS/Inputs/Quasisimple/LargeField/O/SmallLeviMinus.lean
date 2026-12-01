module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviOmega

/-!
# Small Levi lemma, minus type: the reduced identity (node `qs-o-smalllevi`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ}

/-- The model matrix `M₀` of the minus type. -/
@[expose] def oslvMM (b c : K) : Matrix (Fin 2) (Fin 2) K := !![1, b; 0, c]

/-- The matrix of multiplication by `t²/N(t)` on `K[ω]`, `ω² = bω - c`. -/
@[expose] def oslvMat (b c t₀ t₁ N : K) : Matrix (Fin 2) (Fin 2) K :=
  !![(t₀ ^ 2 - c * t₁ ^ 2) / N, -c * ((2 * t₀ * t₁ + b * t₁ ^ 2) / N);
     (2 * t₀ * t₁ + b * t₁ ^ 2) / N,
     (t₀ ^ 2 - c * t₁ ^ 2) / N + b * ((2 * t₀ * t₁ + b * t₁ ^ 2) / N)]

theorem oslv_minus_id (b c s₀ s₁ N : K) (hNd : N = s₀ ^ 2 + b * s₀ * s₁ + c * s₁ ^ 2) (hN : N ≠ 0) :
    oslvXr (oslvMM b c) ![-s₀, -s₁] ∘
    oslvYr (oslvMM b c) ![-s₀ / N, -s₁ / N] ∘
    oslvXr (oslvMM b c) ![1 - s₀, -s₁] ∘
    oslvYr (oslvMM b c) ![1, 0] ∘
    oslvXr (oslvMM b c) ![1, 0] =
      oslvLev N (oslvMat b c s₀ s₁ N) := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  simp only [Function.comp, oslvXr, oslvYr, oslvLev, oslvB, oslvQ, oslvMM, oslvMat]
  ext i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    subst hNd
    ring
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      subst hNd
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      subst hNd
      ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    subst hNd
    ring

theorem oslv_minus_Q (b c : K) (z : Fin 2 → K) :
    oslvQ (oslvMM b c) z = z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 := by
  simp [oslvQ, oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]
  ring

/-- Anisotropy of the binary form. -/
theorem oslv_minus_aniso {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {t₀ t₁ : K}
    (h : t₀ ^ 2 + b * t₀ * t₁ + c * t₁ ^ 2 = 0) : t₀ = 0 ∧ t₁ = 0 := by
  by_cases h1 : t₁ = 0
  · subst h1
    have : t₀ ^ 2 = 0 := by linear_combination h
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 this, rfl⟩
  · exfalso
    apply hirr (t₀ / t₁)
    have : t₁ ^ 2 * ((t₀ / t₁) ^ 2 + b * (t₀ / t₁) + c) = 0 := by
      field_simp; linear_combination h
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h2) h1
    · exact h2

theorem oslv_minus_D [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    b ^ 2 - 4 * c ≠ 0 := by
  intro hD
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by
        have h4 : (4 : K) = 0 := by linear_combination (2 : K) * h2
        rw [h4] at hD; linear_combination hD
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    obtain ⟨s, hs⟩ := isSquare_of_charTwo' c
    apply hirr s
    rw [hb]
    have : s ^ 2 + 0 * s + c = c + c := by rw [hs]; ring
    rw [this]; linear_combination c * h2
  · apply hirr (-b / 2)
    field_simp
    linear_combination (-1) * hD

theorem oslv_minus_det [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ((oslvMM b c) + (oslvMM b c)ᵀ).det ≠ 0 := by
  have := oslv_minus_D hirr
  simp [oslvMM, Matrix.det_fin_two]
  intro h
  apply this
  linear_combination -h

theorem oslv_minus_XY {b c X Y : K} (hN : X ^ 2 + b * X * Y + c * Y ^ 2 = c)
    (hT : 2 * X + b * Y = b) (hY : Y ^ 2 = 1) : (X = 0 ∧ Y = 1) ∨ (X = b ∧ Y = -1) := by
  have hY' : (Y - 1) * (Y + 1) = 0 := by linear_combination hY
  rcases mul_eq_zero.1 hY' with h | h
  · have hY1 : Y = 1 := by linear_combination h
    subst hY1
    have h1 : X * (X + b) = 0 := by linear_combination hN
    have h2 : 2 * X = 0 := by linear_combination hT
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact Or.inl ⟨h3, rfl⟩
    · have hX : X = -b := by linear_combination h3
      subst hX
      by_cases hb : b = 0
      · subst hb; exact Or.inl ⟨by simp, rfl⟩
      · have h22 : (2 : K) = 0 := by
          have : 2 * b = 0 := by linear_combination -h2
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · exact absurd h hb
        refine Or.inr ⟨?_, ?_⟩
        · linear_combination (-b) * h22
        · linear_combination h22
  · have hY1 : Y = -1 := by linear_combination h
    subst hY1
    have h1 : X * (X - b) = 0 := by linear_combination hN
    have h2 : 2 * X = 2 * b := by linear_combination hT
    rcases mul_eq_zero.1 h1 with h3 | h3
    · by_cases hb : b = 0
      · subst hb; exact Or.inr ⟨by simpa using h3, rfl⟩
      · have h22 : (2 : K) = 0 := by
          have : 2 * b = 0 := by rw [← h2, h3, mul_zero]
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · exact absurd h hb
        refine Or.inl ⟨h3, ?_⟩
        linear_combination -h22
    · exact Or.inr ⟨by linear_combination h3, rfl⟩

theorem oslv_minus_iso [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {H : Matrix (Fin 2) (Fin 2) K}
    (hH : ∀ z, oslvQ (oslvMM b c) (H *ᵥ z) = oslvQ (oslvMM b c) z) :
    (H 0 0) ^ 2 + b * H 0 0 * H 1 0 + c * (H 1 0) ^ 2 = 1 ∧
      ((H 0 1 = -c * H 1 0 ∧ H 1 1 = H 0 0 + b * H 1 0) ∨
       (H 0 1 = H 0 0 * b + c * H 1 0 ∧ H 1 1 = - H 0 0)) := by
  have h0 := hH ![1, 0]
  have h1 := hH ![0, 1]
  have h2 := hH ![1, 1]
  simp only [oslv_minus_Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  set p := H 0 0
  set x := H 0 1
  set r := H 1 0
  set y := H 1 1
  have E0 : p ^ 2 + b * p * r + c * r ^ 2 = 1 := by linear_combination h0
  have E1 : x ^ 2 + b * x * y + c * y ^ 2 = c := by linear_combination h1
  have E2 : 2 * p * x + b * (p * y + x * r) + 2 * c * r * y = b := by
    linear_combination h2 - h0 - h1
  refine ⟨E0, ?_⟩
  set X := (p + b * r) * x + c * r * y with hX
  set Y := p * y - r * x with hY
  have eqN : X ^ 2 + b * X * Y + c * Y ^ 2 = c := by
    linear_combination (p ^ 2 + b * p * r + c * r ^ 2) * E1 + c * E0
  have eqT : 2 * X + b * Y = b := by linear_combination E2
  have hD := oslv_minus_D hirr
  have hY2 : Y ^ 2 = 1 := by
    have : (b ^ 2 - 4 * c) * (Y ^ 2 - 1) = 0 := by
      linear_combination (2 * X + b * Y + b) * eqT - 4 * eqN
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD
    · linear_combination h
  have hx : x = p * X - c * r * Y := by
    rw [hX, hY]; linear_combination (-x) * E0
  have hy : y = p * Y + r * X + b * r * Y := by
    rw [hX, hY]; linear_combination (-y) * E0
  rcases oslv_minus_XY eqN eqT hY2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    rw [h3, h4] at hx hy
    constructor
    · linear_combination hx
    · linear_combination hy
  · right
    rw [h3, h4] at hx hy
    constructor
    · linear_combination hx
    · linear_combination hy

/-- Hilbert 90 for the norm-one elements, in coordinates: `μ = t/t̄`. -/
theorem oslv_minus_t [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {p r : K}
    (E0 : p ^ 2 + b * p * r + c * r ^ 2 = 1) :
    ∃ t₀ t₁ N : K, N = t₀ ^ 2 + b * t₀ * t₁ + c * t₁ ^ 2 ∧ N ≠ 0 ∧
      p = (t₀ ^ 2 - c * t₁ ^ 2) / N ∧ r = (2 * t₀ * t₁ + b * t₁ ^ 2) / N := by
  by_cases h : 1 + p = 0 ∧ r = 0
  · obtain ⟨h1, h2⟩ := h
    have hp : p = -1 := by linear_combination h1
    have hD := oslv_minus_D hirr
    refine ⟨-b, 2, 4 * c - b ^ 2, by ring, ?_, ?_, ?_⟩
    · intro h0; apply hD; linear_combination -h0
    · have hN : 4 * c - b ^ 2 ≠ 0 := by intro h0; apply hD; linear_combination -h0
      rw [eq_div_iff hN, hp]; ring
    · have hN : 4 * c - b ^ 2 ≠ 0 := by intro h0; apply hD; linear_combination -h0
      rw [eq_div_iff hN, h2]; ring
  · have hN0 : (1 + p) ^ 2 + b * (1 + p) * r + c * r ^ 2 ≠ 0 := by
      intro h0
      exact h (oslv_minus_aniso hirr h0)
    refine ⟨1 + p, r, (1 + p) ^ 2 + b * (1 + p) * r + c * r ^ 2, rfl, hN0, ?_, ?_⟩
    · rw [eq_div_iff hN0]; linear_combination (1 + p) * E0
    · rw [eq_div_iff hN0]; linear_combination r * E0

theorem oslv_minus_refl4 (b c δ t₀ t₁ N : K) (hNd : N = t₀ ^ 2 + b * t₀ * t₁ + c * t₁ ^ 2)
    (hN : N ≠ 0) (hδ : δ ≠ 0) :
    oslvReflComp (oslvMM b c) [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Fin 2 → K), -δ), ((0 : K), ![t₀, t₁], (0 : K)),
      ((0 : K), ![1, 0], (0 : K))] = oslvLev δ (oslvMat b c t₀ t₁ N) := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  have e1 : oslvNq (oslvMM b c) ((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)) = -1 := by
    simp [oslvNq, oslv_minus_Q]
  have e2 : oslvNq (oslvMM b c) ((1 : K), (fun _ => 0 : Fin 2 → K), -δ) = -δ := by
    simp [oslvNq, oslv_minus_Q]
  have e3 : oslvNq (oslvMM b c) ((0 : K), ![t₀, t₁], (0 : K)) = N := by
    simp [oslvNq, oslv_minus_Q, hNd]
  have e4 : oslvNq (oslvMM b c) ((0 : K), ![1, 0], (0 : K)) = 1 := by
    simp [oslvNq, oslv_minus_Q]
  simp only [oslvReflComp, Function.comp, oslvRefl, e1, e2, e3, e4, oslvLev, oslvB, oslvQ,
    oslvMat, id]
  ext i
  · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    subst hNd
    ring
  · fin_cases i
    · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      subst hNd
      ring
    · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
      field_simp
      subst hNd
      ring
  · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    field_simp
    subst hNd
    ring

theorem oslv_minus_refl5 (b c δ t₀ t₁ N : K) (hNd : N = t₀ ^ 2 + b * t₀ * t₁ + c * t₁ ^ 2)
    (hN : N ≠ 0) (hδ : δ ≠ 0) (E : K) (hEd : E = 4 * c - b ^ 2) (hE : E ≠ 0) :
    oslvReflComp (oslvMM b c) [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)),
      ((1 : K), (fun _ => 0 : Fin 2 → K), -δ), ((0 : K), ![t₀, t₁], (0 : K)),
      ((0 : K), ![1, 0], (0 : K)), ((0 : K), ![-b, 2], (0 : K))] =
      oslvLev δ (oslvMat b c t₀ t₁ N * !![1, b; 0, -1]) := by
  funext ⟨ξ, z, η⟩
  have hz : z = ![z 0, z 1] := by funext u; fin_cases u <;> rfl
  rw [hz]
  have e1 : oslvNq (oslvMM b c) ((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)) = -1 := by
    simp [oslvNq, oslv_minus_Q]
  have e2 : oslvNq (oslvMM b c) ((1 : K), (fun _ => 0 : Fin 2 → K), -δ) = -δ := by
    simp [oslvNq, oslv_minus_Q]
  have e3 : oslvNq (oslvMM b c) ((0 : K), ![t₀, t₁], (0 : K)) = N := by
    simp [oslvNq, oslv_minus_Q, hNd]
  have e4 : oslvNq (oslvMM b c) ((0 : K), ![1, 0], (0 : K)) = 1 := by
    simp [oslvNq, oslv_minus_Q]
  have e5 : oslvNq (oslvMM b c) ((0 : K), ![-b, 2], (0 : K)) = E := by
    simp [oslvNq, oslv_minus_Q, hEd]; ring
  simp only [oslvReflComp, Function.comp, oslvRefl, e1, e2, e3, e4, e5, oslvLev, oslvB, oslvQ,
    oslvMat, id]
  ext i
  · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.mul_apply]
    field_simp
    subst hNd hEd
    ring
  · fin_cases i
    · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
        Matrix.mul_apply]
      field_simp
      subst hNd hEd
      ring
    · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
        Matrix.mul_apply]
      field_simp
      subst hNd hEd
      ring
  · simp [oslvMM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.mul_apply]
    field_simp
    subst hNd hEd
    ring

theorem oslvMat_scale (b c t₀ t₁ N l : K) (hl : l ≠ 0) (hN : N ≠ 0) :
    oslvMat b c (l * t₀) (l * t₁) (l ^ 2 * N) = oslvMat b c t₀ t₁ N := by
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oslvMat] <;> field_simp <;> (try ring) <;> (try simp)

theorem oslv_minus_core [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (j₀ : Fin m)
    {L : GL (OI m (Fin 2)) K} (hL : L ∈ OmG m (oslvMM b c)) {δ : K} (hδ : δ ≠ 0)
    {H : Matrix (Fin 2) (Fin 2) K}
    (hH : ∀ z, oslvQ (oslvMM b c) (H *ᵥ z) = oslvQ (oslvMM b c) z)
    (hLw : ∀ v, (L : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ v =
      oslvLift j₀ (oslvLev δ H) v) :
    ∃ u₁ ∈ Rp m (oslvMM b c), ∃ u₂ ∈ Rm m (oslvMM b c), ∃ u₃ ∈ Rp m (oslvMM b c),
      ∃ u₄ ∈ Rm m (oslvMM b c), ∃ u₅ ∈ Rp m (oslvMM b c), L = u₁ * u₂ * u₃ * u₄ * u₅ := by
  have hnd := oslv_minus_det hirr
  obtain ⟨E0, hcases⟩ := oslv_minus_iso hirr hH
  obtain ⟨t₀, t₁, N, hNd, hN, hp, hr⟩ := oslv_minus_t hirr E0
  have hMat : oslvMat b c t₀ t₁ N = !![H 0 0, -c * H 1 0; H 1 0, H 0 0 + b * H 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oslvMat, hp, hr] <;> ring
  rcases hcases with ⟨h01, h11⟩ | ⟨h01, h11⟩
  · have hHM : H = oslvMat b c t₀ t₁ N := by
      rw [hMat]; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
    subst hHM
    have := (oslv_OmG_both (oslvMM b c) j₀ hnd hL
      [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)), ((1 : K), (fun _ => 0 : Fin 2 → K), -δ),
        ((0 : K), ![t₀, t₁], (0 : K)), ((0 : K), ![1, 0], (0 : K))]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;>
          simp [oslvNq, oslv_minus_Q, hδ, ← hNd, hN])
      (by rw [oslv_minus_refl4 b c δ t₀ t₁ N hNd hN hδ]; exact hLw)).2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, oslvNq,
      oslv_minus_Q] at this
    obtain ⟨ρ, hρ⟩ := this
    have hρ' : δ * N = ρ * ρ := by
      simp at hρ
      rw [hNd]; linear_combination hρ
    have hρ0 : ρ ≠ 0 := by
      rintro rfl; exact mul_ne_zero hδ hN (by simpa using hρ')
    set l := ρ / N with hl
    have hl0 : l ≠ 0 := div_ne_zero hρ0 hN
    have hδl : δ = l ^ 2 * N := by
      rw [hl]; field_simp; linear_combination hρ'
    have hNs : δ = (l * t₀) ^ 2 + b * (l * t₀) * (l * t₁) + c * (l * t₁) ^ 2 := by
      rw [hδl, hNd]; ring
    refine oslv_five (oslvMM b c) j₀ δ _ hLw ![-(l * t₀), -(l * t₁)]
      ![-(l * t₀) / δ, -(l * t₁) / δ] ![1 - l * t₀, -(l * t₁)] ![1, 0] ![1, 0] ?_
    have hid := oslv_minus_id b c (l * t₀) (l * t₁) δ hNs hδ
    rw [hid, hδl, oslvMat_scale b c t₀ t₁ N l hl0 hN]
  · exfalso
    have hHM : H = oslvMat b c t₀ t₁ N * !![1, b; 0, -1] := by
      rw [hMat]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] <;> ring
    subst hHM
    have hD := oslv_minus_D hirr
    have hE : 4 * c - b ^ 2 ≠ 0 := by intro h0; apply hD; linear_combination -h0
    have := (oslv_OmG_both (oslvMM b c) j₀ hnd hL
      [((1 : K), (fun _ => 0 : Fin 2 → K), (-1 : K)), ((1 : K), (fun _ => 0 : Fin 2 → K), -δ),
        ((0 : K), ![t₀, t₁], (0 : K)), ((0 : K), ![1, 0], (0 : K)),
        ((0 : K), ![-b, 2], (0 : K))]
      (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · simp [oslvNq, oslv_minus_Q]
        · simp [oslvNq, oslv_minus_Q, hδ]
        · simp [oslvNq, oslv_minus_Q, ← hNd, hN]
        · simp [oslvNq, oslv_minus_Q]
        · simp [oslvNq, oslv_minus_Q]; intro h0; apply hE; linear_combination h0)
      (by rw [oslv_minus_refl5 b c δ t₀ t₁ N hNd hN hδ _ rfl hE]; exact hLw)).1
    simp at this
    exact absurd this (by decide)

end NikolovSegal.Quasisimple.LargeField.O
