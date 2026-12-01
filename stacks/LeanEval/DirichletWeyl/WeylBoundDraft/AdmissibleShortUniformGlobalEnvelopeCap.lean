module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseGlobalEnvelopeCap
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformInnerEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformInnerEnvelopeCap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformGlobalEnvelopeCap
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

/-- The actual entire transverse F has the sharp global scalar-frequency coefficient.
The lower spectral range uses the true scalar-kernel tail; the other range uses actual
operator-valued stationary phase. No F mass or amplitude-jet estimate is assumed. -/
theorem exists_bound {Q : Type*} (F : UniformLogProfileFamily Q)
    {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hηs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁))
    (ρ : Fin 4 → ℝ) (v₀ v₁ W : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : Q,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ B V : ℝ,0≤B → 0≤V → (∀v,‖κ v‖≤B) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ)
      (P c σ s T Δ b u r₁ r₂ r R : ℝ) (a : Fin 3 → ℝ),
      1≤|P| → 0<c → 0<r → r<R → R≤W → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R →
      (∀v∈tsupport κ,c≤CoshResidualPhase.shape v) →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) → ∀t : Space,∀y : ℝ,
      (1+‖t‖)^N*‖transform χ j l m (F.value α) κ η amp P c σ s T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖ ≤
        (C*‖amp‖*(B*(1+ScaledVariationTransfer.kernelMass)+V)*Δ^N*(Real.exp u)^(-3/2 : ℝ)*R/(1+|P|))/(1+|y|/(1+|P|))^4 := by
  obtain ⟨C₀,hC₀,hb₀⟩ := AdmissibleShortUniformInnerEnvelope.exists_length_bound F ρ v₀ v₁ hA N j l m
  obtain ⟨C₁,hC₁,hb₁⟩ := AdmissibleShortUniformInnerEnvelopeCap.exists_stationary_bound F ρ v₀ v₁ W hA N j l m
  obtain ⟨K,hK,hkb⟩ := ScalarStationaryEnvelope.exists_bound hη hu hηs
  refine ⟨K*(2*C₀+C₁),by positivity,?_⟩
  intro α
  have hΨ := F.smooth α
  have hΨc := F.compact_value α
  intro κ hκ hκc B V hB hV hκb hiκ hvar q χ amp P c σ s T Δ b u r₁ r₂ r R a hP hc hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar t y
  have hR : 0<R := hr.trans hrR
  have hκs' : Function.support κ ⊆ Icc v₀ v₁ := subset_closure.trans hκs
  have hκball : Function.support κ ⊆ Icc (-R) R := by
    intro v hv
    rcases hann hv with hn|hp
    · exact ⟨hn.1,by linarith [hn.2]⟩
    · exact ⟨by linarith [hp.1],hp.2⟩
  have hmass := CompactCutoffMass.bound hκ.continuous hκc hR.le hκball hκb
  let D := B*(1+ScaledVariationTransfer.kernelMass)+V
  have hk := ScaledVariationTransfer.kernelMass_nonneg
  have hD : 0≤D := by dsimp [D];positivity
  have hBD : B≤D := by dsimp [D];nlinarith
  let S := Δ^N*(Real.exp u)^(-3/2 : ℝ)
  have hS : 0≤S := by dsimp [S];positivity
  let f : ℝ → ℂ := fun w => (((1+‖t‖)^N:ℝ):ℂ)*CompactLogMellin.transform
    (density χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ a w) (ProductMellin.verticalLine ρ t)
  have hfn (w : ℝ) : ‖f w‖=(1+‖t‖)^N*‖CompactLogMellin.transform
      (density χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ a w) (ProductMellin.verticalLine ρ t)‖ := by
    dsimp only [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hlen (w : ℝ) : ‖f w‖≤(2*C₀*D*S)*R := by
    rw [hfn]
    have h := hb₀ α κ hκ hκc hκs' χ c σ s T Δ b u r₁ r₂ w a hc hσ hs hΔ hDT hbt hpar t
    apply h.trans
    calc
      _ ≤ C₀*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(2*B*R) := by gcongr
      _ ≤ (2*C₀*D*S)*R := by
        have hh := mul_le_mul_of_nonneg_right hBD (show 0≤2*C₀*S*R by positivity)
        exact le_of_eq_of_le (by first | ring | (dsimp [S]; ring)) (hh.trans_eq (by first | ring | (dsimp [S]; ring)))
  have hstat (w : ℝ) (hw : w≠0) : ‖f w‖≤(C₁*D*S)*R/Real.sqrt |w| := by
    rw [hfn]
    have h := hb₁ α κ hκ hκc B V hB hV hκb hiκ hvar χ c σ s T Δ b u r₁ r₂ w r R a hc hw hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar t
    convert h using 1
    dsimp [D,S]
    ring
  have h := hkb f (2*C₀*D*S) (C₁*D*S) R P (by positivity) (by positivity) hR.le hP hlen hstat y
  have he : (1+‖t‖)^N*‖transform χ j l m (F.value α) κ η amp P c σ s T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖=
      ‖amp‖*‖ShortExponentialMultiplier.kernel η P y*f y‖ := by
    simp only [transform,norm_mul,hfn]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left h (norm_nonneg amp)
  exact hh.trans_eq (by first | ring | (dsimp [D,S]; ring))

end DirichletWeylBound.AdmissibleShortUniformGlobalEnvelopeCap
