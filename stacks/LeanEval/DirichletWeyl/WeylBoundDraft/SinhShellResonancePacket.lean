module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellScaleSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellMellinSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellResonancePacket
open ProductMellin GaussianTransverseChart

/-- If the actual broad, theta and original height supports do not meet, both the original shell
and its literal scalar Mellin coefficient vanish. -/
theorem zero_of_no_support {P : Type*}(F : UniformLogProfileFamily P)(p : P)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u x U : ℝ)
    {r R : ℝ}(hr : 0<r)(hr1 : r≤1/2)(hR : 0<R)(a : Fin 3→ℝ)
    (hno : ¬∃z : Space 4,z∈F.supportSet ∧ scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)) :
    (∀z : Space 4,SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a z=0) ∧
    (∀v : Fin 4→ℂ,∀y : ℝ,SinhShellCoefficientMass.coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a v y=0) := by
  have hzret (z : Space 4)(hz : z∈F.supportSet)(w : ℝ) :
      AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 := by
    by_cases ha : scaled a z∈AdmissibleShortSinhShellSupport.parameterBox
    · have hh : Real.exp (u+z 3)<R/2 := lt_of_not_ge (fun hh=>hno ⟨z,hz,ha,hh⟩)
      exact SinhShellDensitySupport.retained_zero_of_height χ j l m σ s T Δ b Y₁ Y₂ u r hR a z hh.le w
    · exact SinhShellDensitySupport.retained_zero_of_parameters χ j l m σ s T Δ b Y₁ Y₂ u R hr hr1 a z ha w
  have hd (z : Space 4)(y : ℝ) : F.value p z*(Real.exp (2*z 3):ℂ)*
      SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=0 := by
    by_cases hz : F.value p z=0
    · simp only [hz,zero_mul]
    · have hzK := F.support p (subset_closure hz)
      unfold SinhShellTransverseDensity.density
      simp only [hzret z hzK,mul_zero,integral_zero]
  refine ⟨?_,?_⟩
  · intro z
    by_cases hz : F.value p z=0
    · simp only [SinhShellOriginalSeparation.original,hz,zero_mul,mul_zero]
    · have hzK := F.support p (subset_closure hz)
      unfold SinhShellOriginalSeparation.original
      simp only [hzret z hzK,mul_zero,integral_zero]
  · intro v y
    unfold SinhShellCoefficientMass.coefficient SinhShellBroadMellinMass.mellin CompactLogMellin.transform
    simp only [hd,mul_zero,integral_zero]

/-- The original resonance range and actual support discharge both auxiliary lower-scale
conditions in the genuine original MINUS coefficient and shifted Mellin reconstruction. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M j l m : ℕ) :
    ∃K C R₀ : ℝ,1≤K ∧ 0<C ∧ 4≤R₀ ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)
      (σ s T Δ b Y₁ Y₂ u r R X x U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
      0<X → X≤16*T → Real.exp u=X*r → 0<x → x=X*r^3*(a 0*a 1*a 2) → x=U*r^2 →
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
  obtain ⟨K,C,hK,hC,hb⟩ := SinhShellMellinSynthesis.exists_original_packet F ρ M j l m
  obtain ⟨D,hD,hd⟩ := SinhShellScaleSupport.exists_compact_bounds F.compact
  refine ⟨K,C,8192*D,hK,hC,by nlinarith only [hD],?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hR hX hXT he hx hxscale hUscale
  have hR4 : 4≤R := by nlinarith only [hD,hR]
  have hUeq : U=Real.exp u*(a 0*a 1*a 2) := by
    have hr2 : r^2≠0 := pow_ne_zero 2 hr.ne'
    apply (mul_right_cancel₀ hr2)
    rw [←hUscale,hxscale,he]
    ring
  by_cases hsupport : ∃z : Space 4,z∈F.supportSet ∧ scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)
  · obtain ⟨z,hz,ha,hh⟩ := hsupport
    have hscale := SinhShellScaleSupport.scales_of_support hD hR hX hr hXT he hUeq (hd z hz) ha hh
    exact hb p χ σ s T Δ b Y₁ Y₂ u r R x U a hσ hs hΔ hDT hbt hr hr1 hR4 hscale.1 hscale.2 hUscale
  · obtain ⟨ho,hf⟩ := zero_of_no_support F p (PositiveIntervalCutoff.cutoff (1/K) K) χ j l m σ s T Δ b Y₁ Y₂ u x U
      hr hr1 (by linarith only [hR4]) a hsupport
    have hU0 : 0<U := by
      have hh : 0<U*r^2 := by rw [←hUscale];exact hx
      exact pos_of_mul_pos_left hh (sq_nonneg r)
    refine ⟨?_,?_,?_⟩
    · intro v
      unfold CompactLogMellin.transform
      simp only [ho,hf,mul_zero,integral_zero]
    · simp only [hf,norm_zero,mul_zero]
      exact integrable_zero _ _ _
    · simp only [hf,norm_zero,mul_zero,integral_zero]
      positivity

end DirichletWeylBound.SinhShellResonancePacket
