module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZNonprincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.LocalZAllCharacters

open Complex LocalZ LocalZNonprincipal CompleteCharacterSumIntermediate

variable {p : ℕ} [Fact p.Prime]

/-- Transport from the conductor uses its actual primitive inducing character. -/
theorem exists_primitive_inducing {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (d : ℕ) (hd : ψ.conductor = d) (hdiv : d ∣ q) :
    ∃ ψ₀ : DirichletCharacter ℂ d, ψ₀.IsPrimitive ∧ ψ₀.changeLevel hdiv = ψ := by
  subst d
  exact ⟨ψ.primitiveCharacter, ψ.primitiveCharacter_isPrimitive,
    ψ.changeLevel_primitiveCharacter⟩

/-- No auxiliary-character case is omitted at prime level. -/
theorem prime_cases (ψ : DirichletCharacter ℂ (p ^ 1)) : ψ = 1 ∨ ψ.IsPrimitive := by
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ψ.conductor_dvd_level
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (by simpa using he))
  · exact Or.inr he

/-- At level p² every character is principal, primitive, or induced primitively from p. -/
theorem square_cases (ψ : DirichletCharacter ℂ (p ^ 2)) :
    ψ = 1 ∨ ψ.IsPrimitive ∨
      ∃ ψ₀ : DirichletCharacter ℂ p, ψ₀.IsPrimitive ∧ inducedAux ψ₀ = ψ := by
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ψ.conductor_dvd_level
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · exact Or.inl (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (by simpa using he))
  · right; right
    exact exists_primitive_inducing ψ p (by simpa using he) (dvd_pow_self p (by decide : 2 ≠ 0))
  · exact Or.inr (Or.inl he)

/-- Absolute convergence of the genuine local series for every auxiliary character. -/
theorem summable_term (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 / 2 < (s i).re) : Summable (term k ψ χ η s) := by
  rcases hk with rfl | rfl
  · rcases prime_cases ψ with rfl | hψ
    · exact LocalZPrincipal.summable_term 1 (Or.inl rfl) χ hχ η hη0 hη s hs
    · exact primitive_summable 1 (by decide) ψ χ hψ hχ η s
  · rcases square_cases ψ with rfl | hψ | ⟨ψ₀, hψ₀, rfl⟩
    · exact LocalZPrincipal.summable_term 2 (Or.inr rfl) χ hχ η hη0 hη s hs
    · exact primitive_summable 2 (by decide) ψ χ hψ hχ η s
    · exact intermediate_summable ψ₀ hψ₀ χ hχ η s

/-- Joint holomorphy of the actual local series, including all imprimitive auxiliaries. -/
theorem differentiableAt_series (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 / 2 < (s i).re) :
    DifferentiableAt ℂ (series k ψ χ η) s := by
  rcases hk with rfl | rfl
  · rcases prime_cases ψ with rfl | hψ
    · exact LocalZRegularity.differentiableAt_principal_series 1 (Or.inl rfl) χ hχ η hη0 hη s hs
    · exact (primitive_series_differentiable 1 (by decide) ψ χ hψ hχ η hη0).differentiableAt
  · rcases square_cases ψ with rfl | hψ | ⟨ψ₀, hψ₀, rfl⟩
    · exact LocalZRegularity.differentiableAt_principal_series 2 (Or.inr rfl) χ hχ η hη0 hη s hs
    · exact (primitive_series_differentiable 2 (by decide) ψ χ hψ hχ η hη0).differentiableAt
    · exact (intermediate_series_differentiable ψ₀ hψ₀ χ hχ η).differentiableAt

/-- Norm-summability is explicit, for subsequent product rearrangements. -/
theorem summable_norm_term (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 / 2 < (s i).re) :
    Summable (fun n => ‖term k ψ χ η s n‖) :=
  (summable_term k hk ψ χ hχ η hη0 hη s hs).norm

/-- A uniform constant that covers principal and both nonprincipal square-level cases. -/
def squareConstant (σ : ℝ) : ℝ :=
  LocalGeometricSeries.geometricConstant (σ - 1/2)^3 +
    LocalGeometricSeries.geometricConstant (σ - 1/2) + 2

theorem squareConstant_pos (σ : ℝ) (hσ : 1/2 < σ) : 0 < squareConstant σ := by
  have h := LocalGeometricSeries.geometricConstant_pos (sub_pos.mpr hσ)
  unfold squareConstant
  positivity

/-- The full actual p² local series obeys its q^(3/2) bound for every auxiliary character. -/
theorem norm_square_series_le (ψ χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) {σ : ℝ} (hσ : 1/2 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖series 2 ψ χ η s‖ ≤ squareConstant σ * (p : ℝ)^3 := by
  have hG := LocalGeometricSeries.geometricConstant_pos (sub_pos.mpr hσ)
  have h2 : 2 ≤ squareConstant σ := by
    unfold squareConstant
    have hc : 0 ≤ LocalGeometricSeries.geometricConstant (σ - 1/2)^3 := by positivity
    linarith
  rcases square_cases ψ with rfl | hψ | ⟨ψ₀, hψ₀, rfl⟩
  · have h := LocalZPrincipal.norm_series_half_bound 2 (Or.inr rfl) χ hχ η hη0 hη s hσ hs
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold squareConstant; linarith) (by positivity))
  · exact (norm_primitive_primeSquare_series ψ χ hψ hχ η hη0 s).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  · exact (norm_intermediate_series_le ψ₀ hψ₀ χ hχ η hη0 (fun i => hη i 1) s σ hσ.le hs).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- The prime-field cancellation premise is explicit; all other local cases are discharged. -/
theorem norm_prime_series_le_of_local_bound
    (ψ χ : DirichletCharacter ℂ (p ^ 1)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) {σ B : ℝ} (hσ : 1/2 < σ) (hB : 0 ≤ B)
    (hs : ∀ i, σ ≤ (s i).re)
    (hcancel : ∀ ξ : DirichletCharacter ℂ (p ^ 1), ξ.IsPrimitive →
      ‖localCharacterSum χ ξ‖ ≤ B * (p : ℝ)) :
    ‖series 1 ψ χ η s‖ ≤ (squareConstant σ + B) * (p : ℝ)^(3/2 : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hG := LocalGeometricSeries.geometricConstant_pos (sub_pos.mpr hσ)
  rcases prime_cases ψ with rfl | hψ
  · have h := LocalZPrincipal.norm_series_half_bound 1 (Or.inl rfl) χ hχ η hη0 hη s hσ hs
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold squareConstant; linarith) (by positivity))
  · rw [norm_primitive_series 1 (by decide) ψ χ hψ hχ η hη0, pow_one]
    calc
      Real.sqrt (p : ℝ) * ‖localCharacterSum χ ψ‖ ≤ Real.sqrt (p : ℝ) * (B * (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (hcancel ψ hψ) (Real.sqrt_nonneg _)
      _ = B * (p : ℝ)^(3/2 : ℝ) := by
        have he : (p : ℝ)^(1/2 : ℝ) * (p : ℝ) = (p : ℝ)^(3/2 : ℝ) := by
          calc
            _ = (p : ℝ)^(1/2 : ℝ) * (p : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hp]; norm_num
        rw [Real.sqrt_eq_rpow, mul_left_comm, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [squareConstant_pos σ hσ]) (by positivity)

end DirichletWeylBound.LocalZAllCharacters
