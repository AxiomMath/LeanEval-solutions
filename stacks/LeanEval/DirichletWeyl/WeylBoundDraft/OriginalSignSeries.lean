module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutModulusDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalDyadicSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModulusWindowSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSignSeries
open Complex PositivePowerLattice

/-- One original raw Eq4.6 sign, before the different spectral constants are inserted. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (b : Bool) : ℂ :=
  ∑'v : Index,UncutModulusDecay.term χ T b v

/-- The actual original sign at one positive modulus multiplier. -/
def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (b : Bool) (r : ℕ+) : ℂ := by
  letI : NeZero r.val := ⟨r.ne_zero⟩
  exact ∑'v : PrimalPositiveLattice.Index,UncutPrimalTerms.term (r:=r.val) χ T b v

/-- All actual finite smooth modulus windows for one sign. -/
def window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (b : Bool) (N : ℕ) : ℂ :=
  ∑h∈Finset.range N,∑'v : Index,
    (DyadicPartition.piece h ((q:ℝ)*(v.1:ℝ)):ℂ)*UncutModulusDecay.term χ T b v

/-- Retain only genuine natural-good primal scales, for a single original sign. -/
def kept {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (b : Bool) (r : ℕ+) : ℂ := by
  letI : NeZero r.val := ⟨r.ne_zero⟩
  exact ∑'w : NaturalDyadicSeries.RefinedIndex,
    NaturalDyadicSeries.kept q T η (UncutPrimalTerms.term (r:=r.val) χ T b) w

end DirichletWeylBound.OriginalSignSeries
