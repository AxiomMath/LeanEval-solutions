module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernelGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ExceptionalGammaBounds
open Complex Set

/-- Both character parities are bounded on every strictly positive compact real strip.
The lower endpoint is explicit; no uniform bound through a Gamma pole is asserted. -/
theorem exists_gammaFactor_bound {a b : ℝ} (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ),
      a≤s.re → s.re≤b → ‖χ.gammaFactor s‖≤K := by
  have hc : ContinuousOn Real.Gamma (Icc (a/2) ((b+1)/2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0<x; linarith [hx.1])
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro q χ s hs0 hs1
  have hb (z : ℂ) (hz0 : a≤z.re) (hz1 : z.re≤b+1) : ‖Gammaℝ z‖≤max 1 K := by
    calc
      _ ≤ Real.Gamma (z.re/2) := CompletedKernelGrowth.norm_GammaReal_le (by linarith)
      _ ≤ ‖Real.Gamma (z.re/2)‖ := le_abs_self _
      _ ≤ K := hK _ ⟨by linarith,by linarith⟩
      _ ≤ _ := le_max_right _ _
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hb s hs0 (by linarith)
  · apply hb (s+1) <;> simp only [add_re,one_re] <;> linarith

/-- Both central shifted factors are nonzero for every order strictly inside the complementary interval. -/
theorem central_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {ν : ℝ} (hν : |ν|<1/2) :
    χ.gammaFactor (1/2+(ν:ℂ))≠0 ∧ χ.gammaFactor (1/2-(ν:ℂ))≠0 := by
  constructor <;> apply gammaFactor_ne_zero_of_re_pos <;>
    simp only [add_re,sub_re,div_ofNat_re,one_re,ofReal_re] <;>
    linarith [(abs_lt.mp hν).1,(abs_lt.mp hν).2]

end DirichletWeylBound.ExceptionalGammaBounds
