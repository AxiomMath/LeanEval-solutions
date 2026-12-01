module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Generic
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# Finitely many nonzero primes containing a given element in a curve
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Irred

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finite_primes_containing_aux (A : Subalgebra k K) (hA : A.FG) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) (htr : Algebra.trdeg k F = 1)
    (a : A) (ha : a ≠ 0) :
    {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p}.Finite := by
  letI := algAF A F hAF
  haveI : IsScalarTower A F K := algAF_scalarTower A F hAF
  haveI : IsFractionRing A F := algAF_isFractionRing A F hAF hFrac
  haveI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim : ringKrullDim A = 1 := by
    have := (Stacks.KrullDimension.TranscendenceDegree.solution.{u, u, u, 0} k A F).1
    rw [this, htr]
    simp
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})).subset ?_
  rintro p ⟨hp, hpbot, hap⟩
  refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem p).mpr hap⟩, fun q ⟨hq, hle⟩ hqp => ?_⟩
  by_contra hnot
  have hlt : q < p := lt_of_le_of_ne hqp (fun h => hnot (h ▸ le_rfl))
  have hbot : (⊥ : Ideal A) < q := by
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    have : a ∈ q := hle (Ideal.mem_span_singleton_self a)
    rw [h, Ideal.mem_bot] at this
    exact ha this
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h4 : Ideal.height p ≤ 1 := by
    have := Ideal.height_le_ringKrullDim_of_ne_top (I := p) hp.ne_top
    rw [hdim] at this
    exact_mod_cast this
  have a1 : (1 : ℕ∞) ≤ Ideal.height q := le_trans (by simp) h2
  have := (add_le_add_left a1 1).trans h3
  have := this.trans h4
  exact absurd this (by norm_num)

end KLOS.Irred

end
