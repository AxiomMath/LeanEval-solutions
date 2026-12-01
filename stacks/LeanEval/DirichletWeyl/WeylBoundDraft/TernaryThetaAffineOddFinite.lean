module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineOddFinite
open Matrix UpperHalfPlane Complex CongruenceSubgroup
open TernaryThetaLattice TernaryThetaInvariant TernaryGaussianLattice TernaryThetaOddSchwartz

variable {q : ℕ}

open TernaryThetaAffineFinite (finite finite_norm finite_action indexed indexed_norm)

/-- Literal conductor-supported character times the genuine odd real Schwartz test. -/
def term (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) : ℂ :=
  finite χ v*test z τ (real v.val)

lemma summable_term [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) : Summable (term χ z τ) := by
  apply Summable.of_norm
  apply (TernaryThetaOddFinite.summable_test (q*q) z τ).norm.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro v
  rw [term,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (finite_norm χ v)

def raw (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ := ∑'v : Lattice (q*q),term χ z τ v

/-- Conventional negative-half-weight scaling of the actual ramified odd test. -/
def normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ :=
  ((τ.im^(3/2:ℝ):ℝ):ℂ)*raw χ z τ

lemma term_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ (g.val • z) τ (action g v)=term χ z τ v := by
  rw [term,finite_action]
  have hv : real (action g v).val=TernaryTraceZero.conjugate (realMatrix g.val) (real v.val) :=
    real_conjugate g.val v.val
  rw [hv,←realMatrix_smul,test_invariant]
  rfl

/-- The ramified finite correction preserves the ORIGINAL Gamma0(q²) source group. -/
lemma raw_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    raw χ (g.val • z) τ=raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaLattice.reindex g).tsum_eq (fun v=>term χ (g.val • z) τ v)]
  exact tsum_congr (term_action χ g z τ)

lemma normalized_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    normalized χ (g.val • z) τ=normalized χ z τ := by
  rw [normalized,raw_invariant,normalized]

end DirichletWeylBound.TernaryThetaAffineOddFinite
