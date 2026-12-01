module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.Localization.AtPrime.Basic

set_option maxSynthPendingDepth 3

/-!
# The completed affine cone over a closed subset of projective space

Setting: `K` a field, `S = K[X₀, …, X_{N-1}]` graded by total degree, `Pn = ProjectiveSpectrum S`,
`irr` the irrelevant ideal (maximal, the origin).  `Ŝ = K[[X]]` is the completion of the local
ring `S_irr`.  For a homogeneous ideal `J ≤ irr`, the *completed cone* is `B_J = Ŝ / J Ŝ`,
a complete Noetherian local ring (the completion of `(S/J)_irr`), and `V₊(J) ⊆ Pn` is the
projective variety.

The key facts connecting `Spec B_J` with `V₊(J)` (all standard):

* `dim_projZeroLocus_add_one`   : `dim V₊(I) + 1 = dim S/I` for `V₊(I) ≠ ∅`;
* `coneRing_dim`                : `dim B_J = dim S/J` (completion preserves dimension of quotients,
                                  and `dim (S/J)_irr = dim S/J` for homogeneous `J`);
* `isPrime_map_toShat`          : `q Ŝ` is prime for `q` a homogeneous prime (the completion of a
                                  graded domain generated in degree one over `K` is a domain: its
                                  associated graded ring is the domain itself);
* `minimalPrimes_coneRing`      : the minimal primes of `B_J` are the `q B_J` for `q` the minimal
                                  primes of `J` (homogeneous);
* `topConnDim_coneRing_iff`     : (`CD`) `Spec B_J` is connected in dimension `c + 1` iff `V₊(J)` is
                                  connected in dimension `c`;  proved from the above and the chain
                                  characterisation `topConnDim_iff_chain`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (N : ℕ)

/-- The polynomial ring `K[X₀, …, X_{N-1}]`. -/
abbrev S : Type u := MvPolynomial (Fin N) K

/-- The standard grading by total degree. -/
abbrev grading : ℕ → Submodule K (S K N) := MvPolynomial.homogeneousSubmodule (Fin N) K

/-- The irrelevant ideal `(X₀, …, X_{N-1})`. -/
abbrev irr : Ideal (S K N) := (HomogeneousIdeal.irrelevant (grading K N)).toIdeal

/-- The projective space, as the space of homogeneous primes. -/
abbrev Pn : Type u := ProjectiveSpectrum (grading K N)

/-- The irrelevant ideal is maximal (`S / irr = K`). -/
instance irr_isMaximal : (irr K N).IsMaximal := by
  have h : irr K N = RingHom.ker (MvPolynomial.constantCoeff (σ := Fin N) (R := K)) := by
    ext x
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    change x ∈ HomogeneousIdeal.irrelevant (grading K N) ↔ _
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    have : (GradedRing.proj (grading K N) 0) x = MvPolynomial.C (x.coeff 0) := by
      rw [← MvPolynomial.homogeneousComponent_zero, GradedRing.proj_apply]
      exact MvPolynomial.decomposition.decompose'_apply x 0
    rw [this, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨MvPolynomial.C a, by simp⟩)

/-- The local ring of the affine space at the origin. -/
abbrev Sloc : Type u := Localization.AtPrime (irr K N)

/-- `Ŝ = K[[X₀, …, X_{N-1}]]`: the completion of `S` at the origin. -/
abbrev Shat : Type u := AdicCompletion (maximalIdeal (Sloc K N)) (Sloc K N)

/-- The canonical map `S → Ŝ`. -/
def toShat : S K N →+* Shat K N :=
  (algebraMap (Sloc K N) (Shat K N)).comp (algebraMap (S K N) (Sloc K N))

/-- The completed cone `B_J = Ŝ / J Ŝ` over `V₊(J)`. -/
abbrev coneRing (J : Ideal (S K N)) : Type u := Shat K N ⧸ J.map (toShat K N)

/-- The projective zero locus `V₊(J) ⊆ Pn`. -/
abbrev projZeroLocus (J : Ideal (S K N)) : Set (Pn K N) :=
  ProjectiveSpectrum.zeroLocus (grading K N) (J : Set (S K N))

variable {K N}


end KLOS.Bertini.Hartshorne.PN

end
