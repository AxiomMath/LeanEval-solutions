module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedMellinNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistLSeries
open Complex EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
  (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
  (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val)

include hχ hc hT hR in
/-- The actual finite Gauss twist has the exact selected Gamma-completed Dirichlet series in Re s>3. -/
theorem completed_eq (hL : 0≤lam) (hcsq : c^2=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    {s : ℂ} (hs : 3<s.re) :
    OriginalTwistCompletion.completed χ u lam he c s=
      (q:ℂ)^s*SelectedGammaUncompletion.gammaPair (MellinParitySelection.odd (χ (-1)) c)
        (Complex.sqrt (1/4-(lam:ℂ))) s*
        LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s := by
  have hm := (OriginalGaussTwistMellin.selected χ hχ u lam he hc μ hT c hR hL hcsq hs).2
  cases hd : MellinParitySelection.odd (χ (-1)) c
  · simp only [hd,Bool.false_eq_true,ite_false,add_zero] at hm ⊢
    unfold OriginalTwistCompletion.completed SelectedFrickeCompletion.normalized
    rw [hd,hm]
    simp only [SelectedFrickeCompletion.scale,Bool.false_eq_true,ite_false]
    simpa only [Complex.ofReal_natCast] using
      SelectedMellinNormalization.even_constant (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)
        hρ s (Complex.sqrt (1/4-(lam:ℂ))) (LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s)
  · simp only [hd,ite_true] at hm ⊢
    unfold OriginalTwistCompletion.completed SelectedFrickeCompletion.normalized
    rw [hd,hm]
    simp only [SelectedFrickeCompletion.scale,ite_true]
    simpa only [Complex.ofReal_natCast] using
      SelectedMellinNormalization.odd_constant (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)
        hρ s (Complex.sqrt (1/4-(lam:ℂ))) (LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s)

include hχ hc hT hR in
/-- The genuine selected L-function equals the actual normalized Fourier Dirichlet series in its convergent half-plane. -/
theorem LFunction_eq_LSeries (hL : 0≤lam) (hcsq : c^2=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    {s : ℂ} (hs : 3<s.re) :
    OriginalTwistCompletion.LFunction χ u lam he c s=
      LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s := by
  apply SelectedGammaUncompletion.uncomplete_of_completed q _ _
    (OriginalTwistCompletion.completed χ u lam he c)
    (LSeries (OriginalHeckeNormalization.coefficient χ u lam he))
  · exact (MaassSpectralOrderBound.sqrt_bound hL).trans_lt (by linarith)
  · exact completed_eq χ hχ u lam he hc μ hT c hR hL hcsq hρ hs

end DirichletWeylBound.OriginalTwistLSeries
