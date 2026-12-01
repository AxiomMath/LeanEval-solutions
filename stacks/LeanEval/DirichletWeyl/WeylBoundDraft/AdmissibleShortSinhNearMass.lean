module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearMass
open Complex Real MeasureTheory Set Filter
open AdmissibleShortSinhPartition

/-- The original cutoff cannot increase the genuine signed spatial resonance envelope. -/
lemma exists_signed_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → ∀ v : ℝ,
      ‖near χ T Δ Y₁ Y₂ s X R m v‖≤C*SinhResonanceKernel.kernel (X*v) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortMinusSpatialUnit.exists_signed_bound
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R m hΔ hDT hY₁ hY₂ hs hX v
  rw [near,norm_mul]
  exact (mul_le_mul_of_nonneg_right (ShortSmallCutoff.norm_le_one (X*v/R)) (norm_nonneg _)).trans
    (by simpa only [one_mul,original] using hc χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v)

/-- The literal nearzero part has full resonance width X⁻¹, uniformly in the cutoff radius.
No small-v approximation, sign omission or zero-frequency exclusion is used. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖unitNear χ T Δ Y₁ Y₂ X R m‖≤C*Δ*T/X := by
  obtain ⟨A,hA,ha⟩ := exists_signed_bound
  let M : ℝ := |∫ v : ℝ, SinhResonanceKernel.kernel v|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX
  have hb (v : ℝ) : ‖near χ T Δ Y₁ Y₂ 1 X R m v+near χ T Δ Y₁ Y₂ (-1) X R m v‖≤
      (2*A)*SinhResonanceKernel.kernel (X*v) := by
    apply (norm_add_le _ _).trans
    exact (add_le_add (ha χ T Δ Y₁ Y₂ 1 X R m hΔ hDT hY₁ hY₂ (by norm_num) hX v)
      (ha χ T Δ Y₁ Y₂ (-1) X R m hΔ hDT hY₁ hY₂ (by norm_num) hX v)).trans_eq (by ring)
  have hi := norm_integral_le_of_norm_le ((SinhResonanceKernel.integrable_scaled hX).const_mul (2*A))
    (Eventually.of_forall hb)
  rw [integral_const_mul,SinhResonanceKernel.integral_scaled hX] at hi
  have hmass : (∫ v : ℝ, SinhResonanceKernel.kernel v)≤M := by
    dsimp [M];linarith [le_abs_self (∫ v : ℝ, SinhResonanceKernel.kernel v)]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hX.le) (by positivity))
  rw [unitNear,norm_mul]
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hΔ0,abs_of_pos hT0,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq (by ring)

/-- On the original resonance band, the nearzero unit mass is bounded by C Delta.
The actual band endpoints and all frequencies, including zero, are retained. -/
theorem exists_middle_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<X → 0<Y₂ → T/(64*Real.pi)≤X →
      ‖unitNear χ T Δ Y₁ Y₂ X R m‖≤C*Δ := by
  obtain ⟨A,hA,ha⟩ := exists_bound
  refine ⟨A*(64*Real.pi),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hX hY₂ hTX
  apply (ha χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX).trans
  apply (div_le_iff₀ hX).mpr
  have hT : T≤X*(64*Real.pi) := (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hTX
  nlinarith [mul_le_mul_of_nonneg_left hT (show 0≤A*Δ by positivity)]
end DirichletWeylBound.AdmissibleShortSinhNearMass
