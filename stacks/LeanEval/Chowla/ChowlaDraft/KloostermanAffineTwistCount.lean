module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierTwistFibers
public import LeanEval.Chowla.ChowlaDraft.KloostermanAffineAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Twist counts as affine point counts

The number of solutions of a scaled Artin–Schreier twisted equation equals the cardinality of unit affine points of the corresponding Kloosterman cover.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
variable (k : Type*) [Field k] (p : ℕ)

/-- The actual scaled twist solutions are the unit affine points of the corresponding cover. -/
def kloostermanAffineTwistEquiv (a b t c : k) :
    {xy : kˣ×k // xy.2^p-xy.2=t*(a*(xy.1 : k)+b/(xy.1 : k))+c} ≃
      KloostermanAffinePoint k p (t*a) (t*b) c where
  toFun z := ⟨((z.val.1 : k),z.val.2),z.val.1.ne_zero,by
    simpa only [mul_add,mul_div_assoc,mul_assoc] using z.property⟩
  invFun z := ⟨(Units.mk0 z.val.1 z.property.1,z.val.2),by
    simpa only [Units.val_mk0,mul_add,mul_div_assoc,mul_assoc] using z.property.2⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Units.ext rfl
    · rfl
  right_inv _ := rfl

/-- A literal twist count equals the cardinality of actual affine points. -/
theorem artinSchreierTwistCount_eq_kloostermanAffinePoint_card
    (a b t c : k) :
    artinSchreierTwistCount k p (fun x : kˣ => t*(a*(x : k)+b/(x : k))) c =
      Nat.card (KloostermanAffinePoint k p (t*a) (t*b) c) :=
  Nat.card_congr (kloostermanAffineTwistEquiv k p a b t c)

end
end ChowlaAndTwinPrimeOverFqT
