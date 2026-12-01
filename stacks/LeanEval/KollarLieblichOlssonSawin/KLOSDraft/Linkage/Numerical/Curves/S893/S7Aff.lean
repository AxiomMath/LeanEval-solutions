module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S7: elementary facts on the affine line
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable (k : Type u) [Field k]

instance : Nontrivial (AffLine k) := by
  refine ⟨⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum k[X]),
    (⟨Ideal.span {(Polynomial.X : k[X])},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X⟩ :
      PrimeSpectrum k[X]), ?_⟩⟩
  intro h
  have := congrArg PrimeSpectrum.asIdeal h
  have hX : (Polynomial.X : k[X]) ∈ Ideal.span {(Polynomial.X : k[X])} := Ideal.subset_span rfl
  have hX' : (Polynomial.X : k[X]) ∈ (⊥ : Ideal k[X]) := by
    have : (⊥ : Ideal k[X]) = Ideal.span {(Polynomial.X : k[X])} := this
    rw [this]; exact hX
  exact (Polynomial.X_ne_zero (R := k)) (by simpa using hX')

instance : LocallyOfFiniteType (AffLine.toSpec k) := by
  unfold AffLine.toSpec
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The generic point of a nontrivial integral scheme is not closed. -/
theorem not_isClosed_genericPoint {X : Scheme.{u}} [IsIntegral X] [Nontrivial X] :
    ¬ IsClosed ({genericPoint X} : Set X) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥X
  have hc : closure ({genericPoint X} : Set X) = Set.univ := by
    simpa using (genericPoint_spec X).def
  rw [h.closure_eq] at hc
  have hx : x ∈ ({genericPoint X} : Set X) := by rw [hc]; trivial
  have hy : y ∈ ({genericPoint X} : Set X) := by rw [hc]; trivial
  exact hxy (hx.trans hy.symm)

end KLOS.S893

end
