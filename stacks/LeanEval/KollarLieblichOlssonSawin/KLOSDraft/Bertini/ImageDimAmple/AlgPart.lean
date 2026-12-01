module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.LocalSubring

set_option maxSynthPendingDepth 3

/-!
# Algebraicity from a valuative condition (pure algebra)

If `B ⊆ K` is a subring whose fractions fill `K` and every valuation subring containing the
subalgebra `A` also contains `B`, then `K` is algebraic over `A`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.ImageDimAmple

theorem isAlgebraic_of_valuative {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (B : Subring K) (hB : ∀ g : K, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₂ ≠ 0 ∧ g = b₁ / b₂)
    (hV : ∀ V : ValuationSubring K, A.toSubring ≤ V.toSubring → B ≤ V.toSubring) :
    Algebra.IsAlgebraic A K := by
  let R : Subring K := (integralClosure A K).toSubring
  haveI : IsIntegrallyClosedIn R K :=
    (inferInstance : IsIntegrallyClosedIn (integralClosure A K) K)
  have hBR : B ≤ R := by
    intro b hb
    by_contra hbR
    obtain ⟨V, hRV, hbV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hbR
    have hAR : A.toSubring ≤ R := by
      intro a ha
      exact (integralClosure A K).algebraMap_mem ⟨a, ha⟩
    exact hbV (hV V (hAR.trans hRV) hb)
  refine ⟨fun g => ?_⟩
  obtain ⟨b₁, h₁, b₂, h₂, h20, rfl⟩ := hB g
  have i1 : IsIntegral A b₁ := hBR h₁
  have i2 : IsIntegral A b₂ := hBR h₂
  rw [div_eq_mul_inv]
  exact i1.isAlgebraic.mul (IsAlgebraic.inv i2.isAlgebraic)

end KLOS.Bertini.ImageDimAmple

end
