module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNormalizedCoefficientGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.GeneralGL2CubicAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMaassAFEConvergence
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual single AFE series converges from the proved original coefficient bound. -/
theorem summable_one (t : ℝ) :
    Summable (GeneralGL2AFE.oneTerm χ t (OriginalHeckeNormalization.coefficient χ u lam he)) := by
  obtain ⟨C,_,hC⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  exact GeneralGL2AFE.summable_oneTerm χ t _ (k := 2)
    (fun n hn => by simpa only [Real.rpow_two] using hC n hn)

/-- The actual three-index square AFE series converges absolutely. -/
theorem summable_square (t : ℝ) :
    Summable (GeneralGL2AFE.squareTerm χ t (OriginalHeckeNormalization.coefficient χ u lam he)) := by
  obtain ⟨C,_,hC⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  exact GeneralGL2AFE.summable_squareTerm χ t _ (k := 2) (by norm_num)
    (fun n hn => by simpa only [Real.rpow_two] using hC n hn)

/-- The actual four-index cubic AFE series converges absolutely, including the zero-rho1 branch. -/
theorem summable_cubic (t : ℝ) :
    Summable (GeneralGL2AFE.cubicTerm χ t (OriginalHeckeNormalization.coefficient χ u lam he)) := by
  obtain ⟨C,_,hC⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  exact GeneralGL2AFE.summable_cubicTerm χ t _ (k := 2) (by norm_num)
    (fun n hn => by simpa only [Real.rpow_two] using hC n hn)

theorem summable_norm_cubic (t : ℝ) :
    Summable (fun p => ‖GeneralGL2AFE.cubicTerm χ t (OriginalHeckeNormalization.coefficient χ u lam he) p‖) :=
  (summable_cubic χ u lam he t).norm

end DirichletWeylBound.OriginalMaassAFEConvergence
