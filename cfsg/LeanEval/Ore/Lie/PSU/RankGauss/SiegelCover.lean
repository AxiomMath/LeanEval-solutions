module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelCoverSub
public import LeanEval.Ore.Lie.ExcSmall.ParabolicEG

/-!
# SU₆ cover: from the Siegel decomposition and the `GL₃` cover to `f`- and `f⁻¹`-conjugates

If every `A ≠ 1` in `SU₆` is conjugate to `lowerG S₁ · levG M · upperG S₂` with `M` in a class `Good`
covered by `B`- and `B⁻¹`-conjugates (by `SL₃`-elements), and `levG B` (resp. `levG B⁻¹`) is
fixed-point-free on the Hermitian lower (resp. upper) Siegel subgroup, then every `A ∈ SU₆` is a
product of a conjugate of `f = levG B` and a conjugate of `f⁻¹` by elements of `SU₆`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] [Finite K] {σ : K →+* K}

theorem levG_mem_SUn_of_det (hσσ : ∀ x, σ (σ x) = x) (P : GL (Fin 3) K)
    (hP : (P : Matrix (Fin 3) (Fin 3) K).det = 1) : levG σ P ∈ SUn σ 6 := by
  rw [levG_mem_SUn_iff σ hσσ, hP, map_one]

theorem su6_cover_generic (hσσ : ∀ x, σ (σ x) = x) (B : GL (Fin 3) K)
    (Good : GL (Fin 3) K → Prop)
    (H : ∀ A ∈ SUn σ 6, A ≠ 1 → ∃ c ∈ SUn σ 6, ∃ (S₁ S₂ : Matrix (Fin 3) (Fin 3) K)
      (_ : HermM σ S₁) (_ : HermM σ S₂) (M : GL (Fin 3) K), Good M ∧
        c * A * c⁻¹ = lowerG S₁ * levG σ M * upperG S₂)
    (hcov : ∀ M, Good M → ∃ P Q : GL (Fin 3) K, (P : Matrix (Fin 3) (Fin 3) K).det = 1 ∧
      (Q : Matrix (Fin 3) (Fin 3) K).det = 1 ∧ M = P * B * P⁻¹ * (Q * B⁻¹ * Q⁻¹))
    (fpfL : ∀ y ∈ LoS σ, levG σ B * y = y * levG σ B → y = 1)
    (fpfU : ∀ y ∈ UpS σ, levG σ B⁻¹ * y = y * levG σ B⁻¹ → y = 1) :
    ∀ A ∈ SUn σ 6, ∃ P ∈ SUn σ 6, ∃ Q ∈ SUn σ 6,
      A = P * levG σ B * P⁻¹ * (Q * (levG σ B)⁻¹ * Q⁻¹) := by
  intro A hA
  by_cases h1 : A = 1
  · exact ⟨1, one_mem _, 1, one_mem _, by simp [h1]⟩
  obtain ⟨c, hc, S₁, S₂, h₁, h₂, M, hM, hcA⟩ := H A hA h1
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hcov M hM
  set f := levG σ B with hf
  set g₁ := levG σ P * f * (levG σ P)⁻¹ with hg₁
  set g₂ := levG σ Q * f⁻¹ * (levG σ Q)⁻¹ with hg₂
  have hLev : levG σ (P * B * P⁻¹ * (Q * B⁻¹ * Q⁻¹)) = g₁ * g₂ := by
    simp only [levG_mul, levG_inv, hg₁, hg₂, hf]
  -- fixed-point-freeness of the conjugates
  have n₁ : g₁ ∈ Subgroup.normalizer ((LoS σ : Subgroup (GL (Fin 6) K)) : Set (GL (Fin 6) K)) := by
    have := levG_mem_normalizer_LoS (σ := σ) hσσ
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (this P) (this B)) (Subgroup.inv_mem _ (this P))
  have n₂ : g₂ ∈ Subgroup.normalizer ((UpS σ : Subgroup (GL (Fin 6) K)) : Set (GL (Fin 6) K)) := by
    have := levG_mem_normalizer_UpS (σ := σ) hσσ
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (this Q) ?_) (Subgroup.inv_mem _ (this Q))
    rw [levG_inv]; exact this _
  have conjL : ∀ y ∈ LoS σ, ∀ P : GL (Fin 3) K, (levG σ P)⁻¹ * y * levG σ P ∈ LoS σ := by
    intro y hy P
    have := levG_conj_LoS hσσ P⁻¹ hy
    rwa [← levG_inv, inv_inv] at this
  have conjU : ∀ y ∈ UpS σ, ∀ P : GL (Fin 3) K, (levG σ P)⁻¹ * y * levG σ P ∈ UpS σ := by
    intro y hy P
    have := levG_conj_UpS hσσ P⁻¹ hy
    rwa [← levG_inv, inv_inv] at this
  have free₁ : ∀ y ∈ LoS σ, g₁ * y = y * g₁ → y = 1 := by
    intro y hy h
    have := fpfL _ (conjL y hy P) (by
      have h' := congrArg (fun z => (levG σ P)⁻¹ * z * levG σ P) h
      simp only [hg₁] at h'
      calc f * ((levG σ P)⁻¹ * y * levG σ P) = (levG σ P)⁻¹ * (levG σ P * f * (levG σ P)⁻¹ * y) * levG σ P := by group
        _ = (levG σ P)⁻¹ * (y * (levG σ P * f * (levG σ P)⁻¹)) * levG σ P := by rw [h]
        _ = _ := by group)
    calc y = levG σ P * ((levG σ P)⁻¹ * y * levG σ P) * (levG σ P)⁻¹ := by group
      _ = 1 := by rw [this]; group
  have free₂ : ∀ y ∈ UpS σ, g₂ * y = y * g₂ → y = 1 := by
    intro y hy h
    have := fpfU _ (conjU y hy Q) (by
      rw [← levG_inv]
      calc (levG σ B)⁻¹ * ((levG σ Q)⁻¹ * y * levG σ Q) =
            (levG σ Q)⁻¹ * (levG σ Q * f⁻¹ * (levG σ Q)⁻¹ * y) * levG σ Q := by rw [hf]; group
        _ = (levG σ Q)⁻¹ * (y * (levG σ Q * f⁻¹ * (levG σ Q)⁻¹)) * levG σ Q := by rw [h]
        _ = _ := by rw [hf]; group)
    calc y = levG σ Q * ((levG σ Q)⁻¹ * y * levG σ Q) * (levG σ Q)⁻¹ := by group
      _ = 1 := by rw [this]; group
  rw [hLev] at hcA
  have lmem : lowerG S₁ ∈ LoS σ := lowerG_mem_LoS σ h₁
  have umem : upperG S₂ ∈ UpS σ := upperG_mem_UpS σ h₂
  obtain ⟨a, ha, hax⟩ := mul_conj_of_fpf (LoS σ) g₁ n₁ free₁ _ lmem
  obtain ⟨b, hb, hbx⟩ := conj_mul_of_fpf (UpS σ) g₂ n₂ free₂ _ umem
  have hA' : A = c⁻¹ * ((a * g₁ * a⁻¹) * (b * g₂ * b⁻¹)) * c := by
    rw [← hax, ← hbx]
    have : A = c⁻¹ * (c * A * c⁻¹) * c := by group
    rw [this, hcA]; group
  have haS : a ∈ SUn σ 6 := LoS_le_SUn σ ha
  have hbS : b ∈ SUn σ 6 := UpS_le_SUn σ hb
  have hPS := levG_mem_SUn_of_det hσσ P hP
  have hQS := levG_mem_SUn_of_det hσσ Q hQ
  refine ⟨c⁻¹ * a * levG σ P, ?_, c⁻¹ * b * levG σ Q, ?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem hc) haS) hPS
  · exact mul_mem (mul_mem (inv_mem hc) hbS) hQS
  · rw [hA', hg₁, hg₂]; group

/-- `levG C` is fixed-point-free on the Hermitian upper subgroup if `C X C* = X → X = 0`. -/
theorem fpf_upper_of (hσσ : ∀ x, σ (σ x) = x) (C : GL (Fin 3) K)
    (hU : ∀ X : Matrix (Fin 3) (Fin 3) K,
      (C : Matrix (Fin 3) (Fin 3) K) * X * adjN σ (C : Matrix (Fin 3) (Fin 3) K) = X → X = 0) :
    ∀ y ∈ UpS σ, levG σ C * y = y * levG σ C → y = 1 := by
  rintro _ ⟨S, hS, rfl⟩ h
  have h1 : levG σ C * upperG S * (levG σ C)⁻¹ = upperG S := by rw [h]; group
  rw [levG_conj_upper hσσ] at h1
  have h2 := upperG_inj h1
  have h3 : (C : Matrix (Fin 3) (Fin 3) K) * (J3 * S * J3) * adjN σ (C : Matrix (Fin 3) (Fin 3) K) =
      J3 * S * J3 := by
    have e := congrArg (fun Z => J3 * Z * J3) h2
    simp only [adjN_mul, adjN_J3] at e
    simpa only [Matrix.mul_assoc, J3_mul_J3_mul, J3_mul_self, Matrix.mul_one, Matrix.one_mul] using e
  have h4 := hU _ h3
  have h5 : S = 0 := by
    calc S = J3 * (J3 * S * J3) * J3 := by
          simp only [Matrix.mul_assoc, J3_mul_J3_mul, J3_mul_self, Matrix.mul_one]
      _ = 0 := by rw [h4]; simp
  rw [h5, upperG_zero]

/-- `levG C` is fixed-point-free on the Hermitian lower subgroup if `C* X C = X → X = 0`. -/
theorem fpf_lower_of (hσσ : ∀ x, σ (σ x) = x) (C : GL (Fin 3) K)
    (hL : ∀ X : Matrix (Fin 3) (Fin 3) K,
      adjN σ ((C⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * X *
        ((C⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = X → X = 0) :
    ∀ y ∈ LoS σ, levG σ C * y = y * levG σ C → y = 1 := by
  rintro _ ⟨S, hS, rfl⟩ h
  have h1 : levG σ C * lowerG S * (levG σ C)⁻¹ = lowerG S := by rw [h]; group
  rw [levG_conj_lower hσσ] at h1
  rw [hL S (lowerG_inj h1), lowerG_zero]

end CFSG.LeanEval.Ore.SUn
