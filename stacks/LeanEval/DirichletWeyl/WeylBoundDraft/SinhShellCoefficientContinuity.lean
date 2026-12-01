module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCoefficientContinuity
open ProductMellin

/-- Genuine smoothness of the fixed-cutoff scalar coefficient in all five real frequencies. -/
lemma joint {P : Type*}(F : UniformLogProfileFamily P)(p : P)(ρ : Fin 4→ℝ)
    {η : ℝ→ℂ}(hη : ContDiff ℝ ∞ η){u₀ u₁ : ℝ}
    (hηsupp : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁)){q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ)
    {s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R U : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun z : Space 4×ℝ=>SinhShellCoefficientMass.coefficient F p
      η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2) := by
  have hk := ScalarMellinPhaseSup.smooth hη hηsupp (-2*Real.pi*σ*U)
  let G : Space 4×ℝ→ℂ := fun z=>SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R z.2 a z.1
  have hG : ContDiff ℝ ∞ G := SinhShellBroadDensityMass.smooth F p ρ χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a
  have hz (z : Space 4)(y : ℝ)(hz : z∉F.supportSet) : G (z,y)=0 := by
    change SinhShellBroadDensityMass.weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=0
    apply image_eq_zero_of_notMem_tsupport
    exact fun hn=>hz (SinhShellBroadDensityMass.support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a hn)
  have hm : ContDiff ℝ ∞ (fun z : Space 4×ℝ=>SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ z.1) z.2) := by
    simp_rw [SinhShellBroadMellinMass.mellin_eq_fourier]
    exact JointFourierJetMass.smooth hG F.compact hz
  exact (contDiff_const.mul (hk.comp contDiff_snd)).mul hm

end DirichletWeylBound.SinhShellCoefficientContinuity
