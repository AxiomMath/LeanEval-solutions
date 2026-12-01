module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellResonancePacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellArithmeticScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellNormalizedPacket
open ProductMellin GaussianTransverseChart

/-- The exact original MINUS shell has a normalized degree-four coefficient bound with no
auxiliary lower-scale assumptions and no remaining square-root scale ratio. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(M j l m : ℕ) :
    ∃K C R₀ : ℝ,1≤K ∧ 0<C ∧ 4≤R₀ ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)
      (σ s T Δ b Y₁ Y₂ u r R X x U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
      0<X → T/(64*Real.pi)≤X → X≤16*T → Real.exp u=X*r → 0<x → x=X*r^3*(a 0*a 1*a 2) → x=U*r^2 →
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
        C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M := by
  obtain ⟨K,C,R₀,hK,hC,hR₀,hb⟩ := SinhShellResonancePacket.exists_bound F ρ M j l m
  obtain ⟨L,hL,hl⟩ := SinhShellArithmeticScale.exists_comparison F.compact
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨K,C*Real.sqrt L,R₀,hK,by positivity,hR₀,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hR hX hXlo hXT he hx hxscale hUscale
  have h := hb p χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hR hX hXT he hx hxscale hUscale
  refine ⟨h.1,h.2.1,?_⟩
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hU0 : 0<U := by
    have hh : 0<U*r^2 := by rw [←hUscale];exact hx
    exact pos_of_mul_pos_left hh (sq_nonneg r)
  by_cases hsupport : ∃z : Space 4,z∈F.supportSet ∧ scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)
  · obtain ⟨z,hz,ha,hh⟩ := hsupport
    have hc := hl z hz a ha T X r x hT hr hXlo hXT hx hxscale
    have hUdiv : x/r^2=U := by rw [hUscale];field_simp
    rw [hUdiv] at hc
    have hsqrt := CubicShellScale.sqrt_ratio hU0 hL0 hc.1.1
    apply h.2.2.trans
    calc
      _ = (C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M)*(Real.sqrt (T*r)/Real.sqrt U) := by ring
      _ ≤ (C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M)*Real.sqrt L :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = _ := by ring
  · have hzero := SinhShellResonancePacket.zero_of_no_support F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u x U hr hr1 (by linarith only [hR₀,hR]) a hsupport
    simp only [hzero.2,norm_zero,mul_zero,integral_zero]
    positivity

end DirichletWeylBound.SinhShellNormalizedPacket
