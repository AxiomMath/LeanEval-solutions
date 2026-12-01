module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Transport

/-!
# Shape of the standard similarities (node `om_lf_shape`)

A block-diagonal similarity `levGL a b H` (with `b j = ν (a j)⁻¹`) is `d(SL_m) · stdLev 1 1 δ ν H`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om
open NikolovSegal.Quasisimple.LargeField

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem dL_diagGL (aU : Fin m → Kˣ) :
    dL (κ := κ) (A.diagGL aU : GL (Fin m) K) = levGL aU (fun j => (aU j)⁻¹) 1 := by
  apply Units.ext
  have hDi : (((A.diagGL aU)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun i => (((aU i)⁻¹ : Kˣ) : K) := rfl
  have hD : ((A.diagGL aU : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun i => (aU i : K) := rfl
  simp only [dL, levGL_val, hDi, hD, Matrix.diagonal_transpose, Units.val_one]

theorem prod_stdA (hm : 0 < m) (δ : Kˣ) : ∏ j : Fin m, stdA δ j = δ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  simp [stdA, Fin.succ_ne_zero]

theorem levGL_decomp (hm : 0 < m) (a b : Fin m → Kˣ) (H : GL κ K) (ν : Kˣ)
    (hab : ∀ j, b j = ν * (a j)⁻¹) :
    ∃ (a'' : Matrix.SpecialLinearGroup (Fin m) K) (δ : Kˣ),
      levGL a b H = dSL m κ K a'' * stdLev (m := m) 1 1 δ ν H := by
  set δ : Kˣ := ∏ j, a j with hδ
  set aU : Fin m → Kˣ := fun j => a j * (stdA δ j)⁻¹ with haU
  have hdet : (A.diagGL aU : GL (Fin m) K).val.det = 1 := by
    have : (A.diagGL aU : GL (Fin m) K).val = Matrix.diagonal fun i => (aU i : K) := rfl
    rw [this, Matrix.det_diagonal]
    have h1 : (∏ i, (aU i : K)) = ((∏ i, aU i : Kˣ) : K) := by simp
    rw [h1]
    have h2 : (∏ i, aU i) = 1 := by
      simp only [haU, Finset.prod_mul_distrib, Finset.prod_inv_distrib, prod_stdA hm, hδ]
      simp
    rw [h2]; rfl
  refine ⟨⟨(A.diagGL aU : GL (Fin m) K).val, hdet⟩, δ, ?_⟩
  have hsl : dSL m κ K ⟨(A.diagGL aU : GL (Fin m) K).val, hdet⟩ = dL (A.diagGL aU) := by
    show dL (Matrix.SpecialLinearGroup.toGL _) = _
    congr 1
    apply Units.ext
    rfl
  rw [hsl, dL_diagGL, stdLev_one_eq, levGL_mul]
  congr 1
  · funext j; simp [haU]
  · funext j
    rw [hab j]
    simp [haU, mul_comm, mul_left_comm, mul_assoc, mul_inv]
  · simp

/-- Block shape: `X` and `Y` rows are diagonal, `Z` rows stay in `Z`. -/
@[expose] def ShapeOK (ℓ : GL (OI m κ) K) : Prop :=
  (∀ i j, (ℓ : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) j ≠ 0 → j = .inl (.inl i)) ∧
  (∀ i j, (ℓ : Matrix (OI m κ) (OI m κ) K) (.inr i) j ≠ 0 → j = .inr i) ∧
  (∀ k j, (ℓ : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) j ≠ 0 → ∃ k', j = .inl (.inr k'))

theorem levGL_of_shape {ℓ : GL (OI m κ) K} (h : ShapeOK ℓ) :
    ∃ (a b : Fin m → Kˣ) (H : GL κ K), ℓ = levGL a b H := by
  obtain ⟨hX, hY, hZ⟩ := h
  set A : Matrix (OI m κ) (OI m κ) K := (ℓ : Matrix (OI m κ) (OI m κ) K) with hA
  set a : Fin m → K := fun i => A (.inl (.inl i)) (.inl (.inl i)) with ha
  set b : Fin m → K := fun i => A (.inr i) (.inr i) with hb
  set Hm : Matrix κ κ K := fun k l => A (.inl (.inr k)) (.inl (.inr l)) with hHm
  have hAeq : A = Matrix.fromBlocks (Matrix.fromBlocks (Matrix.diagonal a) 0 0 Hm) 0 0
      (Matrix.diagonal b) := by
    ext i j
    rcases i with (i | k) | i <;> rcases j with (j | l) | j
    · by_cases hij : i = j
      · subst hij; simp [ha]
      · have : A (.inl (.inl i)) (.inl (.inl j)) = 0 := by
          by_contra hne
          exact hij (by simpa using hX i _ hne |>.symm)
        simp [this, hij]
    · have : A (.inl (.inl i)) (.inl (.inr l)) = 0 := by
        by_contra hne; simpa using hX i _ hne
      simp [this]
    · have : A (.inl (.inl i)) (.inr j) = 0 := by
        by_contra hne; simpa using hX i _ hne
      simp [this]
    · have : A (.inl (.inr k)) (.inl (.inl j)) = 0 := by
        by_contra hne; simpa using hZ k _ hne
      simp [this]
    · rfl
    · have : A (.inl (.inr k)) (.inr j) = 0 := by
        by_contra hne; simpa using hZ k _ hne
      simp [this]
    · have : A (.inr i) (.inl (.inl j)) = 0 := by
        by_contra hne; simpa using hY i _ hne
      simp [this]
    · have : A (.inr i) (.inl (.inr l)) = 0 := by
        by_contra hne; simpa using hY i _ hne
      simp [this]
    · by_cases hij : i = j
      · subst hij; simp [hb]
      · have : A (.inr i) (.inr j) = 0 := by
          by_contra hne
          exact hij (by simpa using hY i _ hne |>.symm)
        simp [this, hij]
  have hdet : A.det ≠ 0 := by
    have := ℓ.isUnit.map (Matrix.detMonoidHom (n := OI m κ) (R := K))
    exact this.ne_zero
  rw [hAeq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  have hH : Hm.det ≠ 0 := by
    intro h0; apply hdet; rw [h0]; simp
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i h0; apply hdet
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]; simp
  have hb0 : ∀ i, b i ≠ 0 := by
    intro i h0; apply hdet
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]; simp
  refine ⟨fun i => Units.mk0 (a i) (ha0 i), fun i => Units.mk0 (b i) (hb0 i),
    Matrix.GeneralLinearGroup.mkOfDetNeZero Hm hH, ?_⟩
  apply Units.ext
  rw [levGL_val]
  exact hAeq

theorem levGL_ab (M₀ : Matrix κ κ K) (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K) (μ : K)
    (h : ∀ w : OI m κ → K, Qf M₀ (((levGL a b H : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ
      (fun i => σ (w i))) = μ * σ (Qf M₀ w)) (j : Fin m) : (a j : K) * b j = μ := by
  have := h (omp_ins (Pi.single j 1) 0 (Pi.single j 1))
  have hw : (fun i => σ ((omp_ins (Pi.single j (1 : K)) (0 : κ → K) (Pi.single j (1 : K)) : OI m κ → K) i)) =
      omp_ins (Pi.single j 1) 0 (Pi.single j 1) := by
    funext r
    rcases r with (i | k) | i
    · simp [omp_ins, Pi.single_apply]
    · simp [omp_ins]
    · simp [omp_ins, Pi.single_apply]
  rw [hw, levGL_mulVec, om_Qf_ins] at this
  simp only [Qf, omp_vx_ins, omp_vy_ins, omp_vz_ins] at this
  simp [Matrix.mulVec_zero, dotProduct, Pi.single_apply] at this
  simpa using this

end NikolovSegal.Quasisimple.LargeField.O
