module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogTestLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarFourierResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzOperator

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLogChannelTests
open MeasureTheory EffectiveNebentypus NonquadraticLogarithmicChannel
open ScalarSchwartzOperator
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

lemma lap_quarter (f : SchwartzMap ℝ ℂ) :
    (lap (1/4) f : ℝ → ℂ) = LogarithmicCompactOperator.op f := by
  funext r
  rw [lap_apply, LogarithmicCompactOperator.op]
  norm_num

/-- The original unbounded Laplacian action on actual compact Schwartz tests. -/
lemma action (f : CompactTest) :
    ∃ hd : channel χ hχ (f.val.toLp 2 volume) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨channel χ hχ (f.val.toLp 2 volume),hd⟩ =
          channel χ hχ ((lap (1/4) f.val).toLp 2 volume) := by
  have hf := OriginalLogTestLaplacian.action χ hχ f.val (f.val.smooth ⊤) f.property
  have h1 : (LogarithmicCompactOperator.memLp (f.val.smooth ⊤) f.property).toLp f.val =
      f.val.toLp 2 volume := rfl
  have h2 : (LogarithmicCompactOperator.op_memLp (f.val.smooth ⊤) f.property).toLp
      (LogarithmicCompactOperator.op f.val) = (lap (1/4) f.val).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(LogarithmicCompactOperator.op_memLp (f.val.smooth ⊤) f.property).coeFn_toLp,
      (lap (1/4) f.val).coeFn_toLp 2 volume] with r ha hb
    rw [ha,hb]
    exact (congrFun (lap_quarter f.val) r).symm
  simpa only [h1,h2] using hf

lemma image_add (f : SchwartzMap ℝ ℂ) :
    (lap (5/4) f).toLp 2 volume = (lap (1/4) f).toLp 2 volume + f.toLp 2 volume := by
  have he : lap (5/4) f = lap (1/4) f + f := by
    ext r
    simp only [lap_apply,add_apply]
    push_cast
    ring
  rw [he]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _

/-- The true original R₁ recovers each compact logarithmic test from its shifted Laplacian. -/
theorem base_test (f : CompactTest) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (channel χ hχ (image (5/4) f)) = channel χ hχ (f.val.toLp 2 volume) := by
  obtain ⟨hd,ha⟩ := action χ hχ f
  have hi := ResolventOperator.inverse_identity
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ))
    (AutomorphicLaplacian.base_injective (character χ) (norm_character χ))
    ⟨channel χ hχ (f.val.toLp 2 volume),hd⟩
  change AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
    (AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
      ⟨channel χ hχ (f.val.toLp 2 volume),hd⟩ + channel χ hχ (f.val.toLp 2 volume)) = _ at hi
  rw [ha,← map_add,← image_add] at hi
  exact hi

lemma scalar_shift (c : ℝ) (f : SchwartzMap ℝ ℂ) :
    ScalarFourierResolvent.shift c f = lap c f := by
  ext r
  rw [ScalarFourierResolvent.shift_apply,lap_apply]

lemma scalar_test (c : ℝ) (hc : 0<c) (f : CompactTest) :
    ScalarFourierResolvent.resolvent c hc (image c f) = f.val.toLp 2 volume := by
  rw [image,← scalar_shift]
  exact ScalarFourierResolvent.resolvent_shift c hc f.val

end DirichletWeylBound.OriginalLogChannelTests
