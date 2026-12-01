module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseUniform
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRawJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierScaledCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseSpectrumSmall
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The actual compact off-annulus raw packet has arbitrarily small zeroth vertical spectrum,
including its true logarithmic Mellin weight, Jacobian and original spatial normalization. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ w∈tsupport κ, |w|≤1/CarrierSlopeBounds.upper β ∨ 4/CarrierSlopeBounds.lower α≤|w|)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (ρ : Fin 4 → ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ Q T Δ σ b u r₁ r₂ x : ℝ, ∀ a : Fin 3 → ℝ,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → 0≤u → 2*T≤Real.exp u → Q^θ≤T^2/Real.exp u →
    σ^2=1 → |b|=T →
    (∀z∈tsupport Ψ, 0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) → ∀t : Space,
    ‖CompactLogMellin.transform
      (original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖≤C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨C,hC,hb⟩ := CarrierTransverseUniform.exists_bound hα hβ hθ M hS j l m κ hκ hs hoff hΨ.continuous hΨc
  have hec : Continuous (fun z : Space => Real.exp (-∑i,ρ i*z i)) := by
    exact Real.continuous_exp.comp (continuous_finsetSum _
      (fun i _ => continuous_const.mul (ProductMellin.contDiff_coordinate i).continuous)).neg
  obtain ⟨D,hD⟩ := hΨc.exists_bound_of_continuousOn hec.continuousOn
  let E : ℝ := max D 1
  have hE : 0<E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := (volume (tsupport Ψ)).toReal
  have hL : 0≤L := ENNReal.toReal_nonneg
  refine ⟨C*E*(L+1),by positivity,?_⟩
  intro q χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hu hXT hU hσ hbt hpar t
  have hT0 : 0<T := by linarith
  have hR : 0<T/Real.exp u := div_pos hT0 (Real.exp_pos _)
  have hRh : T/Real.exp u≤1/2 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hκR := CarrierScaledCutoff.smooth hκ (T/Real.exp u)
  have hκRc := CarrierScaledCutoff.compact hs hR hRh
  let g := original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a
  let f := CompactLogMellin.weighted g ρ
  have hg : ContDiff ℝ ∞ g := CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκR hκRc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hgc : HasCompactSupport g := CarrierTransverseRawJets.compact_original χ j l m hΨc _ σ T Δ b u r₁ r₂ x a
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted hg ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted hgc ρ
  have hi : Integrable (fun z => ‖f z‖) := (hf.continuous.integrable_of_hasCompactSupport hfc).norm
  have hpoint (z : Space) (hz : z∈tsupport Ψ) :
      ‖f z‖≤C*E*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
    have hd : Real.exp (-∑i,ρ i*z i)≤E := by
      have hh := hD z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    have hh := hb χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hu hXT hU hσ hbt hpar z
    change ‖Real.exp (-∑i,ρ i*z i) • g z‖≤_
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hd hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hzero (z : Space) (hz : z∉tsupport Ψ) : ‖f z‖=0 := by
    simp [f,g,CompactLogMellin.weighted,original_eq,image_eq_zero_of_notMem_tsupport hz]
  have hm : (∫z : Space,‖f z‖)≤C*E*(L+1)*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
    calc
      _ = ∫z in tsupport Ψ,‖f z‖ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ ≤ ∫_z : Space in tsupport Ψ,C*E*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) :=
        setIntegral_mono_on hi.integrableOn (integrableOn_const hΨc.measure_lt_top.ne)
          hΨc.measurableSet hpoint
      _ = L*(C*E*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M)) := by
        rw [setIntegral_const,smul_eq_mul]
        rfl
      _ ≤ _ := by nlinarith [show 0≤C*E*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) by positivity]
  have hh := CompactLogMellin.vertical_bound hg hgc ρ 0
    (by positivity : 0≤C*E*(L+1)*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M))
    (fun k hk => by
      have hk0 : k=0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero] using hm) t
  simpa only [pow_zero,Nat.zero_add,Nat.cast_one,one_mul] using hh

end DirichletWeylBound.CarrierTransverseSpectrumSmall
