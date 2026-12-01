module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogChannelTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarLaplacianDenseRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.DenseResolventIntertwining

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLogChannelResolvent
open MeasureTheory EffectiveNebentypus NonquadraticLogarithmicChannel
open ScalarSchwartzOperator
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual original quotient R₁ intertwines the complete logarithmic channel with the genuine
Fourier resolvent of -d²+5/4. Dense shifted compact tests supply the extension. -/
theorem intertwining :
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)).comp
      (channel χ hχ).toContinuousLinearMap =
    (channel χ hχ).toContinuousLinearMap.comp
      (ScalarFourierResolvent.resolvent (5/4) (by norm_num)) := by
  apply DenseResolventIntertwining.extend
    (fun f : CompactTest => f.val.toLp 2 volume) (image (5/4))
    (ScalarLaplacianDenseRange.denseRange_image (by norm_num))
  · exact OriginalLogChannelTests.base_test χ hχ
  · exact OriginalLogChannelTests.scalar_test (5/4) (by norm_num)

lemma apply (F : H) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (channel χ hχ F) =
      channel χ hχ (ScalarFourierResolvent.resolvent (5/4) (by norm_num) F) :=
  DFunLike.congr_fun (intertwining χ hχ) F

/-- The original closed nonquadratic channel is invariant under the actual original R₁. -/
theorem range_invariant {F : CompactQuotientL2.DomainL2 q}
    (hF : F ∈ (channel χ hχ).toLinearMap.range) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F ∈
      (channel χ hχ).toLinearMap.range := by
  obtain ⟨g,rfl⟩ := hF
  exact ⟨ScalarFourierResolvent.resolvent (5/4) (by norm_num) g, (apply χ hχ g).symm⟩

end DirichletWeylBound.OriginalLogChannelResolvent
