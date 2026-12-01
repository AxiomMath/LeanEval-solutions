module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicCompactOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicTestProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticLogarithmicChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedIncompleteLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalRealLogLaplacian
open MeasureTheory Set EffectiveNebentypus PositiveComplexL2Tests
open NormalizedIncompleteLaplacian NonquadraticEisensteinEmbedding
open LogarithmicL2Functions LogarithmicTestProfiles LogarithmicCompactOperator
open NonquadraticLogarithmicChannel
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- Every real smooth compact logarithmic function is literally an original normalized profile. -/
theorem exists_profile (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ φ : PositiveTestSpace.space, lift (profile φ).val = fun r => (g r:ℂ) := by
  obtain ⟨a,b,hs⟩ := compact_bounds hc
  exact ⟨test g hg hs, lift_height_seed g⟩

lemma channel_profile {g : ℝ → ℂ} (hm : MemLp g 2 volume)
    (φ : PositiveTestSpace.space) (he : lift (profile φ).val = g) :
    channel χ hχ (hm.toLp g) = embedding χ hχ (toLp (profile φ)) := by
  have hv : hm.toLp g = LogarithmicL2Unitary.equiv (toLp (profile φ)) := by
    apply Lp.ext
    refine hm.coeFn_toLp.trans ?_
    have hh := (LogarithmicL2Unitary.equiv_ae (toLp (profile φ))).trans
      (ae_lift (toLp_ae (profile φ)))
    rw [he] at hh
    exact hh.symm
  rw [hv, channel_test, embedding_toLp]

/-- Original unbounded Laplacian action for every real smooth compact logarithmic test. -/
theorem real_action (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hm : MemLp (fun r => (g r:ℂ)) 2 volume)
    (ho : MemLp (op (fun r => (g r:ℂ))) 2 volume) :
    ∃ hd : channel χ hχ (hm.toLp (fun r => (g r:ℂ))) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨channel χ hχ (hm.toLp (fun r => (g r:ℂ))), hd⟩ =
          channel χ hχ (ho.toLp (op (fun r => (g r:ℂ)))) := by
  obtain ⟨φ,hφ⟩ := exists_profile g hg hc
  have hop : lift (profile (OriginalIncompleteLaplacian.lapTest φ)).val =
      op (fun r => (g r:ℂ)) := by
    funext r
    have h := log_profile_lapTest φ r
    change lift (profile (OriginalIncompleteLaplacian.lapTest φ)).val r =
      -deriv (deriv (lift (profile φ).val)) r + (1/4:ℂ)*lift (profile φ).val r at h
    simpa only [hφ, op] using h
  rw [channel_profile χ hχ hm φ hφ, channel_profile χ hχ ho _ hop]
  exact laplacian_embedding_profile χ hχ φ

end DirichletWeylBound.OriginalRealLogLaplacian
