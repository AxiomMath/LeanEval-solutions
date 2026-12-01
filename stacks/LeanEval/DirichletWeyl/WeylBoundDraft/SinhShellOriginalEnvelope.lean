module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellNormalizedPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOriginalEnvelope
open ProductMellin GaussianTransverseChart

/-- Exact original MINUS reconstruction with its true all-y radial coefficient envelope.
No compact spectral-support assumption or auxiliary lower scale hypothesis is imposed. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M N J j l m : ℕ) :
    ∃K C R₀ : ℝ,1≤K ∧ 0<C ∧ 4≤R₀ ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)
      (σ s T Δ b Y₁ Y₂ u r R X x U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
      0<X → T/(64*Real.pi)≤X → X≤16*T → Real.exp u=X*r → 0<x → x=X*r^3*(a 0*a 1*a 2) → x=U*r^2 →
      (∀v : Fin 4→ℂ,
        CompactLogMellin.transform (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) v=
          ∫y : ℝ,ShortMellinSeparation.character (x/U) y*
            SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
              χ j l m σ s T Δ b Y₁ Y₂ u r R U a (CubicPhaseMellin.shift v (-y)) y) ∧
      (∀t : Space 4,∀y : ℝ,(1+‖t‖)^J*
        ‖SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
          χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y‖≤
        C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r)/(1+|y|/(T*r))^N) := by
  obtain ⟨K,C₀,S₀,hK,hC₀,hS₀,hsyn⟩ := SinhShellNormalizedPacket.exists_bound F ρ M j l m
  obtain ⟨D,hD,hd⟩ := SinhShellScaleSupport.exists_compact_bounds F.compact
  obtain ⟨L,hL,hl⟩ := SinhShellArithmeticScale.exists_comparison F.compact
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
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
  obtain ⟨E,hE,he⟩ := SinhShellCoefficientEnvelope.exists_bound F ρ M N J j l m hu
  refine ⟨K,E*B*Real.sqrt L,max S₀ (8192*D),hK,by positivity,hS₀.trans (le_max_left _ _),?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hR hX hXlo hXT hex hx hxscale hUscale
  have hRS : S₀≤R := (le_max_left _ _).trans hR
  have hRD : 8192*D≤R := (le_max_right _ _).trans hR
  have hR4 : 4≤R := hS₀.trans hRS
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hTr0 : 0<T*r := mul_pos hT hr
  have hU0 : 0<U := by
    have hh : 0<U*r^2 := by rw [←hUscale];exact hx
    exact pos_of_mul_pos_left hh (sq_nonneg r)
  refine ⟨(hsyn p χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hRS hX hXlo hXT hex hx hxscale hUscale).1,?_⟩
  intro t y
  by_cases hhas : ∃z : Space 4,z∈F.supportSet ∧ scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)
  · obtain ⟨z,hz,ha,hh⟩ := hhas
    have hUeq : U=Real.exp u*(a 0*a 1*a 2) := by
      have hr2 : r^2≠0 := pow_ne_zero 2 hr.ne'
      apply (mul_right_cancel₀ hr2)
      rw [←hUscale,hxscale,hex]
      ring
    have hscale := SinhShellScaleSupport.scales_of_support hD hRD hX hr hXT hex hUeq (hd z hz) ha hh
    have hc := hl z hz a ha T X r x hT hr hXlo hXT hx hxscale
    have hUdiv : x/r^2=U := by rw [hUscale];field_simp
    rw [hUdiv] at hc
    have hsqrt := CubicShellScale.sqrt_ratio hU0 hL0 hc.1.1
    have hb := he η hη hsupport B (by linarith only [hB]) hj p χ σ s T Δ b Y₁ Y₂ u r R U y a t
      hσ hs hΔ hDT hbt hr hr1 hR4 hscale.1 hscale.2
    apply hb.trans
    let A := E*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r)/(1+|y|/(T*r))^N
    have hid : E*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)/(1+|y|/(T*r))^N=
        A*(Real.sqrt (T*r)/Real.sqrt U) := by
      dsimp [A]
      have hs : (Real.sqrt (T*r))^2=T*r := Real.sq_sqrt hTr0.le
      field_simp
      simpa only [mul_comm] using hs.symm
    rw [hid]
    calc
      _ ≤ A*Real.sqrt L := mul_le_mul_of_nonneg_left hsqrt (by dsimp [A];positivity)
      _ = _ := by dsimp [A];ring
  · have hzero := SinhShellResonancePacket.zero_of_no_support F p η χ j l m σ s T Δ b Y₁ Y₂ u x U
      hr hr1 (by linarith only [hR4]) a hhas
    change (1+‖t‖)^J*‖SinhShellCoefficientMass.coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y‖≤_
    rw [hzero.2,norm_zero,mul_zero]
    positivity

end DirichletWeylBound.SinhShellOriginalEnvelope
