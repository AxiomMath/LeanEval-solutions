module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Scheme

set_option maxSynthPendingDepth 3

/-!
# Open subschemes of `𝔸ⁿ_κ` and Zariski-open subsets of `κⁿ`

The `κ`-points of the affine space `𝔸ⁿ_κ = Spec κ[x₁, …, xₙ]` are the maximal ideals
`ker (eval c)`, `c ∈ κⁿ`.  If `W ⊆ Spec κ[x₁, …, xₙ]` is Zariski open then the set of those `c` whose
point lies in `W` is Zariski open in `κⁿ`, and, transporting along a basis, in any `n`-dimensional
vector space (`KLOS.IsZariskiOpen`).  This is the (only) bridge between the scheme-theoretic
openness statements of KLOS N3.3.a and `KLOS.IsZariskiOpen`.
-/

@[expose] public noncomputable section

universe u v

open AlgebraicGeometry

namespace KLOS

open Module

variable {k : Type u} [Field k]

/-- The `k`-rational point `ker (eval c)` of `Spec k[x₁, …, xₙ]`. -/
def pointOfCoords {n : ℕ} (c : Fin n → k) : PrimeSpectrum (MvPolynomial (Fin n) k) :=
  ⟨RingHom.ker (MvPolynomial.eval c), RingHom.ker_isPrime _⟩

theorem mem_pointOfCoords_iff {n : ℕ} (c : Fin n → k) (p : MvPolynomial (Fin n) k) :
    p ∈ (pointOfCoords c).asIdeal ↔ MvPolynomial.eval c p = 0 :=
  RingHom.mem_ker

/-- The `k`-point of `Spec k[x₁, …, xₙ]` of a vector, through the coordinates of a basis. -/
def pointOfVec {V : Type v} [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)
    (v : V) : PrimeSpectrum (MvPolynomial (Fin n) k) :=
  pointOfCoords fun i => b.repr v i

/-- An open subset `W` of `Spec k[x₁, …, xₙ]` cuts out a Zariski-open subset of `k`-points. -/
theorem isZariskiOpen_preimage_pointOfVec {V : Type v} [AddCommGroup V] [Module k V] {n : ℕ}
    (b : Basis (Fin n) k V) {W : Set (PrimeSpectrum (MvPolynomial (Fin n) k))} (hW : IsOpen W) :
    IsZariskiOpen (k := k) {v : V | pointOfVec b v ∈ W} := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hW.isClosed_compl
  refine ⟨n, b, (I : Set (MvPolynomial (Fin n) k)), ?_⟩
  ext v
  have : pointOfVec b v ∈ Wᶜ ↔ ∀ p ∈ I, MvPolynomial.eval (fun i => b.repr v i) p = 0 := by
    rw [hI, PrimeSpectrum.mem_zeroLocus]
    exact ⟨fun h p hp => (mem_pointOfCoords_iff _ p).1 (h hp),
      fun h p hp => (mem_pointOfCoords_iff _ p).2 (h p hp)⟩
  simpa using this

/-- The open subset of `Spec k[x₁, …, xₙ]` where some coordinate function does not vanish, i.e. the
complement of the origin. -/
def punctured (k : Type u) [Field k] (n : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

end KLOS

end
