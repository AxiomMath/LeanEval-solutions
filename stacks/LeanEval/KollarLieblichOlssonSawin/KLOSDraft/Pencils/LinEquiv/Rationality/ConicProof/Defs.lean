module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Conic proof, definitions: a semilinear Galois action on `k'(X)` and its fixed field

For a finite Galois extension `k'/k`, `GalAct k k'` is an action of `Gal(k'/k)` on the rational function
field `k'(X)` by ring automorphisms extending the given action on the constants `k'`. Its fixed field
`F' ⊂ k'(X)` is the descended function field: `k'(X) / F'` is Galois with group `Gal(k'/k)`.
-/

@[expose] public noncomputable section

namespace KLOS.Conic

open scoped Polynomial

variable (k k' : Type*) [Field k] [Field k'] [Algebra k k']

/-- An action of `Gal(k'/k)` on `k'(X)` by ring automorphisms, extending the action on constants. -/
structure GalAct where
  τ : (k' ≃ₐ[k] k') →* (RatFunc k' ≃+* RatFunc k')
  τ_C : ∀ g c, τ g (RatFunc.C c) = RatFunc.C (g c)

namespace GalAct

variable {k k'} (A : GalAct k k')

lemma algebraMap_eq_C (c : k) :
    algebraMap k (RatFunc k') c = RatFunc.C (algebraMap k k' c) := by
  rw [IsScalarTower.algebraMap_apply k k' (RatFunc k')]
  rfl

/-- The fixed field `F' = k'(X)^G`, an intermediate field of `k'(X) / k`. -/
def fixed : IntermediateField k (RatFunc k') where
  carrier := {x | ∀ g, A.τ g x = x}
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ha g, hb g]
  add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
  algebraMap_mem' := fun c g => by
    rw [algebraMap_eq_C, A.τ_C, AlgEquiv.commutes]
  inv_mem' := fun {a} ha g => by rw [map_inv₀, ha g]

end GalAct

end KLOS.Conic

end
