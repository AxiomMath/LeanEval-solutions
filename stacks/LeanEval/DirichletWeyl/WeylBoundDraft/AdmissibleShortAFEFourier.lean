module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAFEFourier
open Complex MeasureTheory Set Filter CoupledPoissonWeight
open AdmissibleShortUniformIntegral AdmissibleShortUniformRescale AdmissibleShortUniformFourier AFEParameterDecay
open scoped Topology ContDiff FourierTransform

lemma integral_bound (A : ℝ) (hA : 0<A) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (T Δ R X Y₁ Y₂ : ℝ), 1 ≤ Δ → Δ^2 ≤ T → 1 ≤ R → R⁻¹ ≤ X → X ≤ R →
      0 < Y₁ → 0 < Y₂ → ∀ b : Bool,
        (∫ u : Space, ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ X b) u‖) ≤ C*Δ*R^(2*k+1)*T^(k+2)*pair A T Y₁ Y₂ := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortAFEIntegral.unit_deriv_bound A hA k
  let V : ℝ := (volume (tsupport DyadicRescale.profile)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(V+1)*C,by positivity,?_⟩
  intro q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b
  have hT : 0 < T := by nlinarith
  have hE := (pair_pos A hT hY₁.le hY₂.le).le
  have hD : 0<Δ := zero_lt_one.trans_le hΔ
  let f := schwartz χ T (zero_lt_one.trans_le hΔ) hR hXl hXu hY₁ hY₂ b
  have hi : Integrable (fun u : Space => ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ X b) u‖) := by
    change Integrable (fun u : Space => ‖iteratedFDeriv ℝ k (f : Space → ℂ) u‖)
    simpa using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 k
  have hK : IsCompact (tsupport DyadicRescale.profile) := DyadicRescale.compact_profile
  calc
    _ = ∫ u in tsupport DyadicRescale.profile, ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ X b) u‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by rw [deriv_zero χ T Δ Y₁ Y₂ X b k hu,norm_zero])).symm
    _ ≤ ∫ _u : Space in tsupport DyadicRescale.profile, C*Δ*R^(2*k+1)*T^(k+2)*pair A T Y₁ Y₂ := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
      intro u _
      exact hb q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b u
    _ = V*(C*Δ*R^(2*k+1)*T^(k+2)*pair A T Y₁ Y₂) := by rw [setIntegral_const,smul_eq_mul]; rfl
    _ ≤ _ := by nlinarith [show 0 ≤ C*Δ*R^(2*k+1)*T^(k+2)*pair A T Y₁ Y₂ by positivity]

lemma power_bound (A : ℝ) (hA : 0<A) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (T Δ R X Y₁ Y₂ : ℝ), 1 ≤ Δ → Δ^2 ≤ T → 1 ≤ R → R⁻¹ ≤ X → X ≤ R →
      0 < Y₁ → 0 < Y₂ → ∀ (b : Bool) (ξ : Space),
        ‖ξ‖^n*‖𝓕 (unit χ T Δ Y₁ Y₂ X b) ξ‖ ≤ C*Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂ := by
  choose C hC hb using (fun k => integral_bound A hA k)
  let D : ℝ := ∑ i ∈ Finset.range (n+1), C i
  have hD : 0 < D := by
    apply Finset.sum_pos
    · intro i _; exact hC i
    · exact ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨2^n*D,by positivity,?_⟩
  intro q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b ξ
  have hT : 1 ≤ T := by nlinarith
  have hE := (pair_pos A (zero_lt_one.trans_le hT) hY₁.le hY₂.le).le
  have hD : 0<Δ := zero_lt_one.trans_le hΔ
  let f := schwartz χ T (zero_lt_one.trans_le hΔ) hR hXl hXu hY₁ hY₂ b
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (N := ⊤) (K := ⊤)
    (f.smooth ⊤) (fun k i _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f k i)
    (k := 0) (n := n) le_top le_top ξ
  have hp : ‖ξ‖^n*‖𝓕 (unit χ T Δ Y₁ Y₂ X b) ξ‖ ≤
      2^n * ∑ i ∈ Finset.range (n+1), ∫ u : Space, ‖iteratedFDeriv ℝ i (unit χ T Δ Y₁ Y₂ X b) u‖ := by
    simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,
      Finset.range_one,Finset.singleton_product,Finset.sum_map,Function.Embedding.sectR_apply] at h
    exact h
  apply hp.trans
  calc
    _ ≤ 2^n * ∑ i ∈ Finset.range (n+1), C i*Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂ := by
      gcongr with i hi
      exact (hb i q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b).trans (by
        have hi' := Finset.mem_range.mp hi
        have hci := (hC i).le
        gcongr <;> omega)
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul]; dsimp [D]; ring

lemma decay_bound (A : ℝ) (hA : 0<A) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (T Δ R X Y₁ Y₂ : ℝ), 1 ≤ Δ → Δ^2 ≤ T → 1 ≤ R → R⁻¹ ≤ X → X ≤ R →
      0 < Y₁ → 0 < Y₂ → ∀ (b : Bool) (ξ : Space),
        ‖𝓕 (unit χ T Δ Y₁ Y₂ X b) ξ‖ ≤ C*Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂*(1+‖ξ‖)^(-(n:ℝ)) := by
  obtain ⟨C₀,hC₀,hzero⟩ := power_bound A hA 0
  obtain ⟨Cₙ,hCₙ,hpow⟩ := power_bound A hA n
  refine ⟨2^n*(C₀+Cₙ),by positivity,?_⟩
  intro q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b ξ
  have hT : 1 ≤ T := by nlinarith
  have hE := (pair_pos A (zero_lt_one.trans_le hT) hY₁.le hY₂.le).le
  have hD : 0<Δ := zero_lt_one.trans_le hΔ
  have hz : ‖𝓕 (unit χ T Δ Y₁ Y₂ X b) ξ‖ ≤ C₀*(Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂) := by
    have hh := hzero q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b ξ
    simp only [pow_zero,one_mul] at hh
    apply hh.trans
    simp only [←mul_assoc]
    gcongr <;> omega
  have hp : ‖ξ‖^n*‖𝓕 (unit χ T Δ Y₁ Y₂ X b) ξ‖ ≤ Cₙ*(Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂)*1^n := by
    simpa only [one_pow,mul_one,mul_assoc] using hpow q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b ξ
  have hh := RescaledMinusFourier.scaled_weight_bound n (by norm_num : (0:ℝ)<1)
    (norm_nonneg ξ) (norm_nonneg _) (by positivity) hC₀.le hCₙ.le hz hp
  have hbase : 0 < 1+‖ξ‖ := by positivity
  rw [div_one] at hh
  calc
    _ ≤ (2^n*(C₀+Cₙ))*(Δ*R^(2*n+1)*T^(n+2)*pair A T Y₁ Y₂)/(1+‖ξ‖)^n := by
      apply (le_div_iff₀ (pow_pos hbase n)).mpr
      simpa only [mul_comm] using hh
    _ = _ := by rw [Real.rpow_neg hbase.le,Real.rpow_natCast]; ring

end DirichletWeylBound.AdmissibleShortAFEFourier
