module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.AlgGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.AlgSpec

set_option maxSynthPendingDepth 3

/-!
# Infinitely many unique primes over `X - c`

For a Hilbertian field `k` of characteristic zero and a finite-type domain `B` algebraic and
faithful over `k[X]`, there are infinitely many `c ∈ k` such that exactly one prime of `B` contains
`X - c`. The proof combines the primitive-element description of `B` (`AlgGeneric`), the
prime-over-`X - c` analysis (`AlgSpec`), and Hilbert irreducibility (`KLOS.IsHilbertian`).

## Main results
* `KLOS.Link.Lift.HP.fibre_aux` : the set of `c : k` with a unique prime of `B` over `X - C c` is
  infinite.
-/

@[expose] public noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

theorem fibre_aux {k B : Type*} [Field k] [CharZero k] (hk : KLOS.IsHilbertian k)
    [CommRing B] [IsDomain B] [Algebra k[X] B] [FaithfulSMul k[X] B]
    [Algebra.IsAlgebraic k[X] B] [Algebra.FiniteType k[X] B] :
    {c : k | ∃! p : PrimeSpectrum B, algebraMap k[X] B (X - C c) ∈ p.asIdeal}.Infinite := by
  haveI : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (R := k) (A := FractionRing k[X])
      ((IsFractionRing.injective k[X] (FractionRing k[X])).comp C_injective)
  obtain ⟨θ, g, hg, hint, hsep, hgen⟩ := exists_generator (A := k[X]) (B := B)
  have hmon : (minpoly k[X] θ).Monic := minpoly.monic hint
  have hdeg : 0 < (minpoly k[X] θ).natDegree := minpoly.natDegree_pos hint
  have hirr : Irreducible (minpoly k[X] θ) := minpoly.irreducible hint
  have hθ : aeval θ (minpoly k[X] θ) = 0 := minpoly.aeval k[X] θ
  have hker : ∀ h : k[X][X], aeval θ h = 0 → minpoly k[X] θ ∣ h :=
    fun h => minpoly.isIntegrallyClosed_dvd hint
  have hsep' : ((minpoly k[X] θ).map (algebraMap k[X] (RatFunc k))).Separable := by
    let e : FractionRing k[X] ≃ₐ[k[X]] RatFunc k :=
      IsLocalization.algEquiv (nonZeroDivisors k[X]) _ _
    have : (minpoly k[X] θ).map (algebraMap k[X] (RatFunc k)) =
        ((minpoly k[X] θ).map (algebraMap k[X] (FractionRing k[X]))).map (e : FractionRing k[X] →+* RatFunc k) := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun a => (e.commutes a).symm
    rw [this, Polynomial.separable_map]
    exact hsep
  have hH := hk _ hirr hdeg hsep'
  have hZ : {c : k | g.IsRoot c}.Finite := Polynomial.finite_setOf_isRoot hg
  refine (hH.diff hZ).mono ?_
  intro c ⟨hc, hcg⟩
  exact exists_unique_prime hc hθ hcg hgen hker

end KLOS.Link.Lift.HP
end
