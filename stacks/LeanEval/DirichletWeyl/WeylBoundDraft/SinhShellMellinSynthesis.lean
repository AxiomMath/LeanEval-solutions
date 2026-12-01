module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellMellinConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogMellinRatioCharacter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellMellinSynthesis
open ProductMellin SinhShellMellinConvergence

/-- Exact transverse Mellin synthesis of the actual scalar-cutoff MINUS shell, with the true
negative-y shear and the shell Jacobian in its scalar coefficient. -/
theorem transform_raw {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {η : ℝ→ℂ}{c d : ℝ}(hη : ContDiff ℝ ∞ η)(hc : 0<c)(heta : Function.support η⊆Icc c d)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R : ℝ){r x U : ℝ}
    (hr : 0<r)(hx : 0<x)(hU : 0<U)(a : Fin 3→ℝ)(v : Fin 4→ℂ) :
    CompactLogMellin.transform (SinhShellResidualSeparation.raw F p η χ j l m σ s T Δ b Y₁ Y₂ u r R x U a) v=
      ∫y : ℝ,ShortMellinSeparation.character (x/U) y*
        SinhShellCoefficientMass.coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (CubicPhaseMellin.shift v (-y)) y := by
  have hp (z : Space 4) :
      Complex.exp (-∑i,v i*(z i:ℂ))*SinhShellResidualSeparation.raw F p η χ j l m σ s T Δ b Y₁ Y₂ u r R x U a z=
      ∫y : ℝ,(r:ℂ)*ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y*
        (Complex.exp (-∑i,v i*(z i:ℂ))*ShortMellinSeparation.character
          ((x/U)*CubicPhaseMellin.ratio (expPoint z)) y*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R y a z) := by
    rw [SinhShellResidualSeparation.raw_eq F p hη hc heta χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R hx hU a z,
      ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    unfold density
    ring
  change (∫z : Space 4,Complex.exp (-∑i,v i*(z i:ℂ))*_)=_
  simp_rw [hp]
  have hi := (SinhShellMellinConvergence.integrable_joint F p hη hc heta χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr x U a v).const_mul (r:ℂ)
  have hi' : Integrable (fun z : Space 4×ℝ=>(r:ℂ)*ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) z.2*
      (Complex.exp (-∑i,v i*(z.1 i:ℂ))*ShortMellinSeparation.character
        ((x/U)*CubicPhaseMellin.ratio (expPoint z.1)) z.2*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R z.2 a z.1)) := by
    simpa only [mul_assoc] using hi
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  filter_upwards [] with y
  rw [SinhShellCoefficientMass.coefficient,SinhShellBroadMellinMass.mellin,CompactLogMellin.transform,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [LogMellinRatioCharacter.weighted_character (div_pos hx hU)]
  unfold density
  ring

/-- The actual uncut original MINUS shell has exactly the scalar coefficient whose degree-four
joint mass was proved; no assumed representation or spectral support occurs. -/
theorem exists_original_synthesis {P : Type*}(F : UniformLogProfileFamily P) : ∃C : ℝ,1≤C ∧
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ},
      s^2=1 → 1≤Δ → Δ≤T → |b|≤T → ∀Y₁ Y₂ u R r x U : ℝ,∀a : Fin 3→ℝ,
      0<r → r≤1/2 → 0<x → 0<U → x=U*r^2 → ∀v : Fin 4→ℂ,
      CompactLogMellin.transform (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) v=
        ∫y : ℝ,ShortMellinSeparation.character (x/U) y*
          SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/C) C)
            χ j l m σ s T Δ b Y₁ Y₂ u r R U a (CubicPhaseMellin.shift v (-y)) y := by
  obtain ⟨C,hC,hb⟩ := SinhShellOriginalSeparation.exists_original_eq F
  refine ⟨C,hC,?_⟩
  intro p q χ j l m σ s T Δ b hs hΔ hDT hb' Y₁ Y₂ u R r x U a hr hr1 hx hU hscale v
  have he : SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a=
      SinhShellResidualSeparation.raw F p (PositiveIntervalCutoff.cutoff (1/C) C) χ j l m σ s T Δ b Y₁ Y₂ u r R x U a :=
    funext (hb p χ j l m σ s T Δ b Y₁ Y₂ u r R x U a hr hr1 hU.ne' hscale)
  rw [he]
  exact transform_raw F p (PositiveIntervalCutoff.contDiff _ _) (by positivity : 0<(1/C)/2)
    (PositiveIntervalCutoff.support (by positivity) (by linarith only [hC])) χ j l m σ hs hΔ hDT hb' Y₁ Y₂ u R hr hx hU a v

/-- A single fixed cutoff and a uniform mass constant describe the exact original MINUS shell
Mellin coefficient. The cutoff's real logarithmic derivatives are actually bounded here. -/
theorem exists_original_packet {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M j l m : ℕ) :
    ∃K C : ℝ,1≤K ∧ 0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)
      (σ s T Δ b Y₁ Y₂ u r R x U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U → x=U*r^2 →
      (∀v : Fin 4→ℂ,
        CompactLogMellin.transform (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) v=
          ∫y : ℝ,ShortMellinSeparation.character (x/U) y*
            SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
              χ j l m σ s T Δ b Y₁ Y₂ u r R U a (CubicPhaseMellin.shift v (-y)) y) ∧
      Integrable (fun z : Space 4×ℝ=>(1+‖verticalLine ρ z.1‖)^4*
        ‖SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
          χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2‖) ∧
      (∫z : Space 4×ℝ,(1+‖verticalLine ρ z.1‖)^4*
        ‖SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
          χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2‖)≤
        C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r)/Real.sqrt U := by
  obtain ⟨K,hK,he⟩ := exists_original_synthesis F
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  let η := PositiveIntervalCutoff.cutoff (1/K) K
  let u₀ := Real.log ((1/K)/2)
  let u₁ := Real.log (2*K)
  have hlo : 0<(1/K)/2 := by positivity
  have hhi : 0<2*K := by positivity
  have hlt : (1/K)/2<2*K := by
    have h := (div_le_one hK0).mpr hK
    nlinarith only [h,hK]
  have hu : u₀<u₁ := Real.log_lt_log hlo hlt
  have hη : ContDiff ℝ ∞ η := PositiveIntervalCutoff.contDiff _ _
  have hsupport : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) := by
    dsimp only [u₀,u₁]
    rw [Real.exp_log hlo,Real.exp_log hhi]
    exact PositiveIntervalCutoff.support (by positivity) hK0
  obtain ⟨B,hB,hjets⟩ := CompactJetBounds.exists_jet_bound
    (ExponentialPhaseMellin.contDiff_logAmplitude hη) isCompact_Icc 5
  have hj (k : ℕ)(hk : k≤5)(z : ℝ)(hz : z∈Icc u₀ u₁) :
      ‖iteratedDeriv k (ExponentialPhaseMellin.logAmplitude η) z‖≤B := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hjets k hk z hz
  obtain ⟨D,hD,hd⟩ := SinhShellCoefficientMass.exists_bound F ρ M j l m hu
  refine ⟨K,D*B,hK,by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R x U a hσ hs hΔ hDT hb hr hr1 hR hTr hU hscale
  have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU
  have hx : 0<x := by rw [hscale];positivity
  have h := hd η hη hsupport B (by linarith only [hB]) hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hb hr hr1 hR hTr hU
  exact ⟨he p χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT]) hb.le Y₁ Y₂ u R r x U a hr hr1 hx hU0 hscale,
    h.1,h.2⟩

end DirichletWeylBound.SinhShellMellinSynthesis
