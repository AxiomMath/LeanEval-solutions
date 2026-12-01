module

public import Mathlib.Analysis.Normed.Operator.Prod
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileFamilyDef

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.UniformLogProfileFamily

lemma compact_value {P : Type*} (F : UniformLogProfileFamily P) (p : P) : HasCompactSupport (F.value p) :=
  F.compact.of_isClosed_subset isClosed_closure (F.support p)

/-- Pulling back along the norm-one first projection does not increase a jet norm. -/
lemma norm_fst_le {G : ProductMellin.Space 4 → ℂ} (hG : ContDiff ℝ ∞ G)
    (N : ℕ) (p : ProductMellin.Space 4 × ℝ) :
    ‖iteratedFDeriv ℝ N (fun p : ProductMellin.Space 4 × ℝ=>G p.1) p‖≤
      ‖iteratedFDeriv ℝ N G p.1‖ := by
  let L := ContinuousLinearMap.fst ℝ (ProductMellin.Space 4) ℝ
  have he := L.iteratedFDeriv_comp_right hG p (by simp : (N:ℕ∞ω)≤∞)
  change iteratedFDeriv ℝ N (fun p : ProductMellin.Space 4 × ℝ=>G p.1) p=_ at he
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ N G (L p)‖*∏_i : Fin N,(1:ℝ) := by
      gcongr
      exact ContinuousLinearMap.norm_fst_le ℝ (ProductMellin.Space 4) ℝ
    _ = _ := by simp [L]
end DirichletWeylBound.UniformLogProfileFamily
