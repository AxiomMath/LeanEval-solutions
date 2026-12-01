module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.FibreChi

set_option maxSynthPendingDepth 3

/-!
# Algebraically trivial classes are numerically trivial

The intersection numbers `(L_v · M)` are constant in the `K`-point `v` of a connected base `V`,
since `χ(L_v ⊗ M)` is (Euler characteristic of a proper flat family is locally constant).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

variable {K : Type u} [Field K] {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) [IsProper f]
  (hdim : topologicalKrullDim S = 2)

/-- Algebraically trivial classes are numerically trivial. -/
theorem algTrivSubgroup_le_numTriv : algTrivSubgroup f ≤ numTrivSubgroup f hdim := by
  refine AddSubgroup.closure_le _ |>.2 ?_
  rintro x ⟨R, _, _, _, _, L, v, v', rfl⟩
  rw [SetLike.mem_coe, mem_numTrivSubgroup]
  intro y
  have e := chiHat_fibre_eq f (specOver K R) L y _ _ (specPt_comp v) (specPt_comp v')
  have e0 := chiHat_fibre_eq f (specOver K R) L 0 _ _ (specPt_comp v) (specPt_comp v')
  simp only [add_zero] at e0
  have : pic2 f hdim.le (fibreClass f (specOver K R) L (specPt v') (specPt_comp v') - fibreClass f (specOver K R) L (specPt v) (specPt_comp v)) y =
      pic2 f hdim.le (fibreClass f (specOver K R) L (specPt v') (specPt_comp v')) y - pic2 f hdim.le (fibreClass f (specOver K R) L (specPt v) (specPt_comp v)) y := by
    show (picForm f hdim.le) _ y = (picForm f hdim.le) _ y - (picForm f hdim.le) _ y
    rw [map_sub]; rfl
  rw [this, pic2_eq_chiHat f hdim.le, pic2_eq_chiHat f hdim.le, e, e0]
  ring

end KLOS.Descent.Lnt.G3
