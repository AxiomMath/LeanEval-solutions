module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Integral closure under standard-etale base change

If the base has no new integral elements in `B`, then a standard-etale algebra has no new integral elements after the corresponding base change.
-/

namespace ChowlaAndTwinPrimeOverFqT
open scoped TensorProduct

/-- If the base has no new integral elements in B, a standard-étale algebra has no new
integral elements after the corresponding base change. -/
theorem standardEtale_integral_baseChange_exists {R S B : Type*}
    [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
    [Algebra.IsStandardEtale R S] (hR : integralClosure R B=⊥) {x : S ⊗[R] B}
    (hx : IsIntegral S x) : ∃ s : S, algebraMap S (S ⊗[R] B) s=x := by
  apply Algebra.mem_bot.mp
  apply (Algebra.adjoin_le ?_) (mem_adjoin_map_integralClosure_of_isStandardEtale x hx)
  rintro _ ⟨y,hy,rfl⟩
  rw [hR] at hy
  obtain ⟨r,rfl⟩ := Algebra.mem_bot.mp hy
  exact Algebra.mem_bot.mpr ⟨algebraMap R S r,by simp⟩

end ChowlaAndTwinPrimeOverFqT
