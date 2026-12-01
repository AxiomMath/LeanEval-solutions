module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistZero

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistMellinData
open Complex MeasureTheory Set EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]

/-- Conclusions proved for the literal original finite twist: actual vanishing, a genuinely convergent
Dirichlet series, and the exact parity-selected Mellin formula at conductor scale q. -/
def Data (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val) (c : ℂ) : Prop :=
  (OriginalHeckeCoefficients.coefficient χ u lam he 1=0 → OriginalGaussTwist.function χ u lam he=0) ∧
  ∀ s : ℂ, 3<s.re →
    LSeriesSummable (OriginalHeckeNormalization.coefficient χ u lam he) s ∧
    let δ := MellinParitySelection.odd (χ (-1)) c
    let r : ℂ := if δ then 1 else 0
    let a : ℂ := if δ then I*OriginalHeckeCoefficients.coefficient χ u lam he 1
      else OriginalHeckeCoefficients.coefficient χ u lam he 1/2
    IntegrableOn (fun y : ℝ => SelfFrickeCompletion.profile (OriginalGaussTwist.function χ u lam he) δ y*
      (y:ℂ)^(s-3/2)) (Ioi 0) ∧
    MaassMellinCompletion.completed (SelfFrickeCompletion.profile (OriginalGaussTwist.function χ u lam he) δ) q s=
      (q:ℂ)^(s-1/2)*(a*(Real.pi:ℂ)^(-s)*Gamma ((s+r+Complex.sqrt (1/4-(lam:ℂ)))/2)*
        Gamma ((s+r-Complex.sqrt (1/4-(lam:ℂ)))/2)*LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s)

/-- Genuine original eigen-equations construct the entire right-Mellin data, without regularity,
Fourier expansion, interchange, twist symmetry or nonvanishing assumptions. -/
theorem data (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hL : 0≤lam)
    (μ : ℕ → ℝ)
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
    (c : ℂ) (hcsq : c^2=1) (hR : OriginalReflection.operator χ u.val=c • u.val) :
    Data χ u lam he c := by
  refine ⟨OriginalGaussTwistZero.function_zero χ hχ u lam he hc μ hT c hR,fun s hs => ?_⟩
  exact ⟨OriginalNormalizedCoefficientGrowth.summable χ u lam he hs,
    OriginalGaussTwistMellin.selected χ hχ u lam he hc μ hT c hR hL hcsq hs⟩

end DirichletWeylBound.OriginalTwistMellinData
