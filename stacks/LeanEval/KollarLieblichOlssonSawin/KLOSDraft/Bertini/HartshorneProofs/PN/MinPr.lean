module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Irred
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.MinPrAux
import StacksFrontier.RingTheory.GradedAlgebra.Proj.HomogeneousPrimes
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.AffineCone
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

set_option maxSynthPendingDepth 3

/-!
# Minimal primes of the completed cone

For a proper homogeneous ideal `J`, the minimal primes of `JŜ` are exactly the ideals `qŜ` with
`q` a minimal prime of `J`; equivalently, the minimal primes of `B_J = Ŝ / JŜ` are the `qB_J`.
The proof uses going-down for the flat extension `S → Ŝ` (`MinPrAux`), contraction of extended
primes, and analytic irreducibility (`Irred`).

## Main results
* `KLOS.Bertini.Hartshorne.PN.minimalPrimes_map_toShat` : ideal-level version for `J Ŝ`.
* `KLOS.Bertini.Hartshorne.PN.minimalPrimes_coneRing` : minimal primes of `B_J` are the `qB_J`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- Ideal-level version: the minimal primes of `J Ŝ` are the `q Ŝ`, `q` a minimal prime of `J`. -/
theorem minimalPrimes_map_toShat (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) :
    (J.map (toShat K N)).minimalPrimes = (fun q : Ideal (S K N) => q.map (toShat K N)) '' J.minimalPrimes := by
  have hq_hom : ∀ q ∈ J.minimalPrimes, q.IsHomogeneous (grading K N) := fun q hq =>
    Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes _ hJ hq
  have hq_irr : ∀ q ∈ J.minimalPrimes, q ≤ irr K N := fun q hq =>
    Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top (hq_hom q hq)
      hq.1.1.ne_top
  have hq_prime : ∀ q ∈ J.minimalPrimes, (q.map (toShat K N)).IsPrime := fun q hq =>
    haveI := hq.1.1
    isPrime_map_toShat q (hq_hom q hq)
  ext P
  constructor
  · intro hP
    haveI hPp : P.IsPrime := hP.1.1
    haveI : (P.comap (toShat K N)).IsPrime := Ideal.comap_isPrime _ _
    have hJc : J ≤ P.comap (toShat K N) := Ideal.map_le_iff_le_comap.1 hP.1.2
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hJc
    haveI := hq.1.1
    haveI := hasGoingDown_toShat (K := K) (N := N)
    haveI : P.LiesOver (P.comap (toShat K N)) := ⟨rfl⟩
    obtain ⟨P1, hP1le, hP1p, hP1o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q)
      (q := P.comap (toShat K N)) P hqle
    have hP1J : J.map (toShat K N) ≤ P1 := by
      rw [Ideal.map_le_iff_le_comap]
      have : P1.comap (toShat K N) = q := hP1o.1.symm
      rw [this]; exact hq.1.2
    have hPP1 : P ≤ P1 := hP.2 ⟨hP1p, hP1J⟩ hP1le
    have hP1 : P1 = P := le_antisymm hP1le hPP1
    have hcq : P.comap (toShat K N) = q := by
      have := hP1o.1.symm
      rwa [hP1] at this
    refine ⟨q, hq, ?_⟩
    have h1 : q.map (toShat K N) ≤ P := by
      rw [← hcq]; exact Ideal.map_comap_le
    have := hq_prime q hq
    refine le_antisymm h1 (hP.2 ⟨this, ?_⟩ h1)
    exact Ideal.map_mono hq.1.2
  · rintro ⟨q, hq, rfl⟩
    haveI := hq.1.1
    haveI := hq_prime q hq
    refine ⟨⟨hq_prime q hq, Ideal.map_mono hq.1.2⟩, ?_⟩
    rintro P'' ⟨hP''p, hJP''⟩ hle
    have hc : P''.comap (toShat K N) ≤ q := by
      have := Ideal.comap_mono (f := toShat K N) hle
      rwa [comap_map_toShat_aux q (hq_irr q hq)] at this
    haveI : (P''.comap (toShat K N)).IsPrime := Ideal.comap_isPrime _ _
    have hqle : q ≤ P''.comap (toShat K N) :=
      hq.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.1 hJP''⟩ hc
    exact Ideal.map_le_iff_le_comap.2 hqle

/-- **Minimal primes of the completed cone.**  For a homogeneous ideal `J ≠ ⊤`, the minimal primes of
`B_J = Ŝ/JŜ` are exactly the images of `q Ŝ`, `q` a minimal prime of `J` (these are homogeneous, and
`qŜ` is prime by `isPrime_map_toShat`).  (`S_irr → Ŝ` is faithfully flat, so going-down: a minimal
prime of `Ŝ` over `JŜ` contracts to a minimal prime `q` of `J`; and `qŜ` is prime hence equal.) -/
theorem minimalPrimes_coneRing (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) :
    minimalPrimes (coneRing K N J) =
      (fun q : Ideal (S K N) => (q.map (toShat K N)).map (Ideal.Quotient.mk (J.map (toShat K N)))) ''
        J.minimalPrimes := by
  have hmin : ∀ I : Ideal (Shat K N), minimalPrimes (Shat K N ⧸ I) =
      Ideal.map (Ideal.Quotient.mk I) '' I.minimalPrimes := by
    intro I
    have h := Ideal.minimalPrimes_eq_comap (I := I)
    ext P
    constructor
    · intro hP
      refine ⟨Ideal.comap (Ideal.Quotient.mk I) P, ?_, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P⟩
      rw [h]; exact ⟨P, hP, rfl⟩
    · rintro ⟨Q, hQ, rfl⟩
      rw [h] at hQ
      obtain ⟨P', hP', rfl⟩ := hQ
      rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P']
  rw [hmin, minimalPrimes_map_toShat J hJ hJ1, Set.image_image]


end KLOS.Bertini.Hartshorne.PN

end
