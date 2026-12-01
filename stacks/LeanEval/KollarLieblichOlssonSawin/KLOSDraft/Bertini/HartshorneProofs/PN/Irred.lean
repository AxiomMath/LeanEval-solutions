module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.IrredBridge

set_option maxSynthPendingDepth 3

/-!
# Analytic irreducibility of the cone over an irreducible variety

For a proper homogeneous prime `q` of `S = K[X₀,…,X_N]`, the extension `qŜ` to the power series
ring `Ŝ = K[[X]]` is prime: the associated graded ring of `(S/q)_irr` for the `irr`-adic filtration
is the domain `S/q`, and a complete Noetherian local ring with domain associated graded ring is a
domain.  This makes the completed cone over an irreducible projective variety irreducible.

## Main results
* `KLOS.Bertini.Hartshorne.PN.isPrime_map_toShat` : `q Ŝ` is prime for a homogeneous prime
  `q ≠ ⊤`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- **Analytic irreducibility of the cone over an irreducible variety.**  For a homogeneous prime
`q ≠ ⊤`, `q Ŝ` is a prime ideal of `Ŝ`.  (`S/q` is a graded domain generated in degree one over
`K`; the associated graded ring of `(S/q)_irr` for the `irr`-adic filtration is `S/q`, a domain;
a complete Noetherian local ring with domain associated graded is a domain; and
`Ŝ/qŜ = ((S/q)_irr)^`.) -/
theorem isPrime_map_toShat (q : Ideal (S K N)) [q.IsPrime] (hq : q.IsHomogeneous (grading K N)) :
    (q.map (toShat K N)).IsPrime := by
  obtain ⟨Φ, hΦ⟩ := Irred.exists_powerSeriesEquiv (K := K) (N := N)
  have h1 : (q.map (Irred.ι K N)) = Irred.Pset q :=
    le_antisymm (Irred.map_le_Pset hq) (Irred.Pset_le_map hq)
  have h2 : (q.map (Irred.ι K N)).IsPrime := by rw [h1]; exact Irred.isPrime_Pset q
  have h3 : toShat K N = (Φ : Irred.PS K N →+* Shat K N).comp (Irred.ι K N) :=
    RingHom.ext fun p => (hΦ p).symm
  rw [h3, ← Ideal.map_map]
  exact Ideal.map_isPrime_of_equiv Φ


end KLOS.Bertini.Hartshorne.PN

end
