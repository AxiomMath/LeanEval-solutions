module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpectralMoments
open CoshLocalizedBounds CoshNormalForm CoshLocalizedAmplitude

def moment (H : SchwartzMap ℝ ℂ) (k : ℕ) : ℝ := ∫ ξ : ℝ, ‖ξ‖^k*‖(𝓕 H) ξ‖

lemma integrable_moment (H : SchwartzMap ℝ ℂ) (k : ℕ) :
    Integrable (fun ξ : ℝ => ‖ξ‖^k*‖(𝓕 H) ξ‖) := (𝓕 H).integrable_pow_mul volume k

/-- A degree-k Fourier moment needs actual derivative masses only through k+2 in dimension one. -/
theorem exists_moment_bound (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (H : SchwartzMap ℝ ℂ) (B : ℝ), 0≤B →
      (∀ i≤k+2, derivativeMass H i≤B) → moment H k≤C*B := by
  let J : ℝ := ∫ ξ : ℝ, (1+‖ξ‖)^(-2 : ℝ)
  let A : ℝ := 2^(k+2)*(k+3)
  have hJ : 0≤J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨4*(1+A)*(J+1),by positivity,?_⟩
  intro H B hB hb
  have h0 (ξ : ℝ) : ‖(𝓕 H) ξ‖≤B := by
    have h := fourier_power_bound H 0 ξ
    simp only [pow_zero,one_mul,Nat.zero_add,Finset.range_one,Finset.sum_singleton] at h
    exact h.trans (hb 0 (by omega))
  have hhigh (ξ : ℝ) : ‖ξ‖^(k+2)*‖(𝓕 H) ξ‖≤A*B := by
    apply (fourier_power_bound H (k+2) ξ).trans
    calc
      _ ≤ 2^(k+2)*∑ _i ∈ Finset.range (k+2+1), B := by
        gcongr with i hi
        exact hb i (by have := Finset.mem_range.mp hi;omega)
      _ = _ := by simp [A];ring
  have hpoint (ξ : ℝ) : ‖ξ‖^k*‖(𝓕 H) ξ‖≤4*(1+A)*B*(1+‖ξ‖)^(-2 : ℝ) := by
    have h := pow_mul_le_of_le_of_pow_mul_le (k := k) (l := 2)
      (norm_nonneg ξ) (norm_nonneg ((𝓕 H) ξ)) (h0 ξ) (hhigh ξ)
    calc
      _ ≤ 2^2*(B+A*B)*(1+‖ξ‖)^(-2 : ℝ) := by simpa only [Nat.cast_ofNat] using h
      _ = _ := by ring
  have hi : Integrable (fun ξ : ℝ => (1+‖ξ‖)^(-2 : ℝ)) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ)<2)
  calc
    moment H k ≤ ∫ ξ : ℝ, 4*(1+A)*B*(1+‖ξ‖)^(-2 : ℝ) :=
      integral_mono (integrable_moment H k) (hi.const_mul _) hpoint
    _ = (4*(1+A)*B)*J := integral_const_mul _ _
    _ ≤ _ := by nlinarith

lemma exists_localized_moment_bound (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (B : ℝ), 0≤B →
      (∀ i≤k+2, ∀ v, ‖iteratedFDeriv ℝ i g v‖≤B) →
        moment (localizedSchwartz g hg) k≤C*B := by
  choose c hc hb using exists_localized_deriv_integral_bound
  let D : ℝ := ∑ i∈Finset.range (k+3), c i
  have hD : 0<D := Finset.sum_pos (fun i _ => hc i) (by simp)
  have hcD (i : ℕ) (hi : i≤k+2) : c i≤D :=
    Finset.single_le_sum (fun j _ => (hc j).le)
      (show i∈Finset.range (k+3) from Finset.mem_range.mpr (by omega))
  obtain ⟨C,hC,hM⟩ := exists_moment_bound k
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro g hg B hB hbounds
  apply (hM (localizedSchwartz g hg) (D*B) (mul_nonneg hD.le hB) ?_).trans_eq (mul_assoc _ _ _).symm
  intro i hi
  exact (hb i g hg B hB (fun j hj v => hbounds j (hj.trans hi) v)).trans
    (mul_le_mul_of_nonneg_right (hcD i hi) hB)

/-- Actual normalized mixed amplitude jets of any finite order, retaining their T power. -/
lemma exists_normalized_deriv_bound (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ : ℝ),
      1≤T → 0<y₁ → 0<y₂ → ∀ i≤N, ∀ v,
        ‖iteratedFDeriv ℝ i (normalizedAmplitude χ l m T y₁ y₂) v‖≤C*T^N := by
  choose c hc hb using (fun i => PlusCoshAmplitude.exists_jet_schwartz 0 i l m)
  let C : ℝ := ∑ i∈Finset.range (N+1), c i
  have hC : 0<C := Finset.sum_pos (fun i _ => hc i) (by simp)
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ hT hy₁ hy₂ i hi v
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂,
    PlusCoshAmplitude.iteratedDeriv_jet_v χ i l m hT hy₁ hy₂]
  have hcC : c i≤C := Finset.single_le_sum (fun j _ => (hc j).le)
    (show i∈Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  have h := hb i χ T y₁ y₂ v hT hy₁ hy₂
  simp only [pow_zero,div_one] at h
  exact h.trans (mul_le_mul hcC (pow_le_pow_right₀ hT hi) (by positivity) hC.le)

/-- Genuine Fourier moments of the localized normal-form amplitude, with all constants preceding q,T,y. -/
theorem exists_actual_moment_bound (k l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
      (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂),
      moment (actualSchwartz χ l m hT hy₁ hy₂) k≤C*T^(k+2) := by
  obtain ⟨A,hA,hAb⟩ := exists_localized_moment_bound k
  obtain ⟨B,hB,hBb⟩ := exists_normalized_deriv_bound (k+2) l m
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro q χ T y₁ y₂ hT hy₁ hy₂
  exact (hAb _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂) (B*T^(k+2))
    (by positivity) (hBb χ T y₁ y₂ hT hy₁ hy₂)).trans_eq (by ring)

/-- All localized derivative masses through N have the same explicit T^N upper bound. -/
lemma exists_actual_masses (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
      (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂),
      ∀ i≤N, derivativeMass (actualSchwartz χ l m hT hy₁ hy₂) i≤C*T^N := by
  choose c hc hb using exists_localized_deriv_integral_bound
  let D : ℝ := ∑ i∈Finset.range (N+1), c i
  have hD : 0<D := Finset.sum_pos (fun i _ => hc i) (by simp)
  obtain ⟨B,hB,hBb⟩ := exists_normalized_deriv_bound N l m
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T y₁ y₂ hT hy₁ hy₂ i hi
  have hcD : c i≤D := Finset.single_le_sum (fun j _ => (hc j).le)
    (show i∈Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  have h := hb i _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂) (B*T^N) (by positivity)
    (fun j hj v => hBb χ T y₁ y₂ hT hy₁ hy₂ j (hj.trans hi) v)
  exact h.trans ((mul_le_mul_of_nonneg_right hcD (by positivity)).trans_eq (by ring))

end DirichletWeylBound.CoshSpectralMoments
