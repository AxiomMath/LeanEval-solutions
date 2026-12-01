module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapeSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicExteriorMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogTransformLinearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicFullSpectrum
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder CarrierParabolicCutoff

/-- The actual full central profile, including v=0, has sharp original spatial saving and a
fixed tenth-power transition cost. The physical outer cutoff and both carrier signs remain. -/
theorem central_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A)(j l m : ℕ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hψs : Function.support ψ⊆Icc (-1:ℝ) 1)
    {β D : ℝ}(hβ : 0≤β)(hD : 0<D) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q)(σ T Δ b u r₁ r₂ x : ℝ)(a : Fin 3→ℝ),
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤β*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) →
    let κ := central ψ (D*CarrierParabolicScale.radius T (Real.exp u))
    ∀t : Space,(1+‖t‖)^10*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖≤
        C*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11 := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  obtain ⟨L₀,hLb⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨L,hL,hL₀⟩ : ∃ L : ℝ, 0≤L ∧ L₀≤L := ⟨max L₀ 0,le_max_right _ _,le_max_left _ _⟩
  have hb (v : ℝ) : ‖ψ v‖≤L+1 := by
    have h := hLb v
    linarith
  obtain ⟨C,hC,hc⟩ := CarrierShapeSpectrum.exists_bound F ρ hA 10 j l m
  let I : ℝ := ∫v : ℝ,‖CarrierDyadicPartition.cutoff v‖
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  let B : ℝ := 8*β*D^2*Real.cosh 1^2
  have hB : 0≤B := by dsimp [B];positivity
  refine ⟨2*C*(1+B)^10*(L+1)*D*(I+1),by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar
  let U := T^2/Real.exp u
  have hU : 0≤U := by dsimp [U];positivity
  have hRp := CarrierParabolicScale.positive hT (Real.exp_pos u)
  dsimp only
  intro t
  have hm := hc p _ (smooth hψ _) (compact hψc _) χ σ T Δ b u r₁ r₂ x a
    (B*(1+U)) (by positivity) (fun v hv=>shape hψs hT (Real.exp_pos u) hβ hD hx hv)
    hσ hΔ hDT hbt hpar t
  apply hm.trans
  have hmass := mass hψ hψc (mul_pos hD hRp) (by positivity : 0≤L+1) hb
  have hlen := CarrierParabolicScale.length hT (Real.exp_pos u)
  have hpol : 1+B*(1+U)≤(1+B)*(1+U) := by nlinarith
  calc
    _ ≤ C*((1+B)*(1+U))^10*(Real.exp u)^(-3/2:ℝ)*
      ((L+1)*(D*CarrierParabolicScale.radius T (Real.exp u))*I) := by gcongr
    _ ≤ C*((1+B)*(1+U))^10*(Real.exp u)^(-3/2:ℝ)*
      ((L+1)*(D*(2*(1+U)/T))*(I+1)) := by gcongr; linarith
    _ = _ := by rw [mul_pow];dsimp only [U];ring

/-- The full original compact parabolic profile has actual tenth-order radial Mellin decay.
The finite physical shell sum retains Delta^22 and an explicit eleventh-power transition loss. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A){ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)
    {δ : ℝ}(hδ : δ≤1/4)(hψs : Function.support ψ⊆Icc (-δ) δ)
    {α β γ D : ℝ}(hα : 0<α)(hβ : 0<β)(hγ : 0≤γ)(hD : 1≤D)(hDhigh : 4≤CarrierSlopeBounds.lower α*D)
    (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀σ T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3∧scaled a z∈A) →
    (∀z∈F.supportSet,α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u) →
    ∀t : Space,(1+‖t‖)^10*‖CompactLogMellin.transform
      (original χ j l m (F.value p) ψ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖≤
      C*Δ^22*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11 := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  have hψs' : Function.support ψ⊆Icc (-1:ℝ) 1 := by
    intro v hv
    have hh := hψs hv
    constructor <;> linarith [hh.1,hh.2]
  have hDp : 0<D := by linarith
  obtain ⟨C,hC,hc⟩ := central_bound F ρ hA j l m hψ hψs' hγ hDp
  obtain ⟨J,hJ,hj⟩ := CarrierParabolicExteriorMass.exists_spectrum_bound F ρ hA hψ hδ hψs hα hβ hγ hD hDhigh 10 j l m
  refine ⟨C+2*J,by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ t
  let R := D*CarrierParabolicScale.radius T (Real.exp u)
  let κ₁ := CarrierParabolicCutoff.central ψ R
  let κ₂ := CarrierParabolicCutoff.exterior ψ R
  have hk₁ : ContDiff ℝ ∞ κ₁ := CarrierParabolicCutoff.smooth hψ R
  have hk₂ : ContDiff ℝ ∞ κ₂ := hψ.mul (contDiff_const.sub (CarrierDyadicPartition.smooth_cutoff.comp (by fun_prop)))
  have hc₁ : HasCompactSupport κ₁ := CarrierParabolicCutoff.compact hψc R
  have hc₂ : HasCompactSupport κ₂ := hψc.mul_right
  have hDT' : Δ≤T := by nlinarith
  let f := original χ j l m (F.value p) κ₁ σ T Δ b u r₁ r₂ x a
  let g := original χ j l m (F.value p) κ₂ σ T Δ b u r₁ r₂ x a
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hk₁ hc₁ hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hg := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hk₂ hc₂ hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ₁ σ T Δ b u r₁ r₂ x a
  have hgc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ₂ σ T Δ b u r₁ r₂ x a
  have he : original χ j l m (F.value p) ψ σ T Δ b u r₁ r₂ x a=fun z=>f z+g z := by
    calc
      _ = original χ j l m (F.value p) (fun v=>κ₁ v+κ₂ v) σ T Δ b u r₁ r₂ x a :=
        congrArg (fun κ=>original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (CarrierParabolicCutoff.split ψ R)
      _ = _ := CarrierCompactLinearity.original_add χ j l m (F.value p) hk₁ hk₂ hc₁ hc₂ σ hΔ hDT' hbt.le u r₁ r₂ x a
  have hm₁ := hc p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar t
  have hm₂ := hj p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ t
  rw [he,CompactLogTransformLinearity.transform_add hf.continuous hg.continuous hfc hgc]
  have hlen := CarrierParabolicScale.length hT (Real.exp_pos u)
  have hd22 : 1≤Δ^22 := one_le_pow₀ hΔ
  have hV : 1≤1+T^2/Real.exp u := by linarith [div_nonneg (sq_nonneg T) (Real.exp_pos u).le]
  have hVpow : 1+T^2/Real.exp u≤(1+T^2/Real.exp u)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hV (by norm_num : 1≤(11:ℕ))
  calc
    _ ≤ (1+‖t‖)^10*(‖CompactLogMellin.transform f (ProductMellin.verticalLine ρ t)‖+
      ‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1+‖t‖)^10*‖CompactLogMellin.transform f (ProductMellin.verticalLine ρ t)‖+
      (1+‖t‖)^10*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖ := by ring
    _ ≤ C*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11+
      J*Δ^22*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u) := add_le_add hm₁ hm₂
    _ ≤ C*Δ^22*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11+
      J*Δ^22*(Real.exp u)^(-3/2:ℝ)*(2*(1+T^2/Real.exp u)/T) := by
        apply add_le_add _ (mul_le_mul_of_nonneg_left hlen (by positivity))
        calc
          _ = C*1*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11 := by ring
          _ ≤ _ := by gcongr
    _ = C*Δ^22*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11+
      (2*J*Δ^22*(Real.exp u)^(-3/2:ℝ)/T)*(1+T^2/Real.exp u) := by ring
    _ ≤ C*Δ^22*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^11+
      (2*J*Δ^22*(Real.exp u)^(-3/2:ℝ)/T)*(1+T^2/Real.exp u)^11 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.CarrierParabolicFullSpectrum
