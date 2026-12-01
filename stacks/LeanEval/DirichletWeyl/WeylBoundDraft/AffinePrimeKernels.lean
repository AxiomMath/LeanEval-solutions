module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffinePrimeKernels
open UpperHalfPlane AffinePrimeSupport TernaryGaussianLattice
open TernaryThetaSchwartz TernaryThetaOddSchwartz

/-- Injection into the unchanged level-N lattice. -/
def lattice {N : ℕ} {r : ZMod (2*N)} (v : Fiber N r) : TernaryThetaLattice.Lattice N :=
  ⟨v.val,lower_dvd v.property⟩

lemma lattice_injective (N : ℕ) (r : ZMod (2*N)) : Function.Injective (lattice (N:=N) (r:=r)) := by
  intro v w h
  apply Subtype.ext
  exact congrArg (fun u : TernaryThetaLattice.Lattice N=>u.val) h

lemma summable_gaussian (N : ℕ) (r : ZMod (2*N)) (z τ : ℍ) :
    Summable (fun v : Fiber N r=>gaussian z τ (real v.val)) := by
  have h := (TernaryThetaKernel.summable (N:=N) z τ).comp_injective (lattice_injective N r)
  apply h.congr
  intro v
  rw [TernaryThetaSchwartz.gaussian_apply]
  exact (TernaryThetaPartialDerivatives.scalarTerm_eq_term z τ (lattice v)).symm

lemma summable_test (N : ℕ) [NeZero N] (r : ZMod (2*N)) (z τ : ℍ) :
    Summable (fun v : Fiber N r=>test z τ (real v.val)) := by
  have hs := (TernaryThetaOddFinite.summable_test N z τ).comp_injective (lattice_injective N r)
  exact hs

def evenRaw (N : ℕ) (r : ZMod (2*N)) (z τ : ℍ) : ℂ :=
  ∑'v : Fiber N r,gaussian z τ (real v.val)
def oddRaw (N : ℕ) (r : ZMod (2*N)) (z τ : ℍ) : ℂ :=
  ∑'v : Fiber N r,test z τ (real v.val)
def even (N : ℕ) (r : ZMod (2*N)) (z τ : ℍ) : ℂ :=
  (Real.sqrt τ.im:ℂ)*evenRaw N r z τ
def odd (N : ℕ) (r : ZMod (2*N)) (z τ : ℍ) : ℂ :=
  ((τ.im^(3/2:ℝ):ℝ):ℂ)*oddRaw N r z τ

lemma evenRaw_original {q : ℕ} (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    evenRaw (q*q) 1 z τ=TernaryThetaAffineEvenFinite.raw χ z τ := by
  unfold evenRaw TernaryThetaAffineEvenFinite.raw TernaryThetaAffineEvenFinite.term
  rw [TernaryThetaAffineIndex.tsum_selected]
  exact (originalEquiv (q*q)).tsum_eq (fun v=>gaussian z τ (real v.val.val))

lemma oddRaw_original {q : ℕ} (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    oddRaw (q*q) 1 z τ=TernaryThetaAffineOddFinite.raw χ z τ := by
  unfold oddRaw TernaryThetaAffineOddFinite.raw TernaryThetaAffineOddFinite.term
  rw [TernaryThetaAffineIndex.tsum_selected]
  exact (originalEquiv (q*q)).tsum_eq (fun v=>test z τ (real v.val.val))

lemma even_original {q : ℕ} (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    even (q*q) 1 z τ=TernaryThetaAffineEvenFinite.normalized χ z τ := by
  rw [even,TernaryThetaAffineEvenFinite.normalized,evenRaw_original χ]

lemma odd_original {q : ℕ} (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    odd (q*q) 1 z τ=TernaryThetaAffineOddFinite.normalized χ z τ := by
  rw [odd,TernaryThetaAffineOddFinite.normalized,oddRaw_original χ]

end DirichletWeylBound.AffinePrimeKernels
