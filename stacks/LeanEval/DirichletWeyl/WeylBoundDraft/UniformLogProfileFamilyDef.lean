module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound

/-- A family with one compact support and one bound for each finite list of logarithmic jets.
Concrete cutoff families below construct these fields from one smooth compact parameter family. -/
structure UniformLogProfileFamily (P : Type*) where
  value : P → ProductMellin.Space 4 → ℂ
  supportSet : Set (ProductMellin.Space 4)
  compact : IsCompact supportSet
  smooth : ∀p,ContDiff ℝ ∞ (value p)
  support : ∀p,tsupport (value p)⊆supportSet
  jets : ∀N : ℕ,∃D : ℝ,1≤D ∧ ∀p : P,∀j≤N,∀z∈supportSet,
    ‖iteratedFDeriv ℝ j (value p) z‖≤D

end DirichletWeylBound
