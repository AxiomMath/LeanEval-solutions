module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The conjugation map `C_Q(t) →* Aut E` (generic part of P5A, piece A′)

Let `t` have order `5`, `E ≤ C_Q(t)` with trivial centre and `|Aut E| = 2 |E|`, `|C_Q(t)| = 10 |E|`,
and let `q ∈ C_Q(t)` normalise `E` and act as an outer automorphism.  Then conjugation gives a
surjection `C_Q(t) →* Aut E` with kernel `⟨t⟩`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup

variable {Q : Type*} [Group Q]

/-- Conjugation by an element normalising `E`, as an automorphism of `E`. -/
def conjAutOf (E : Subgroup Q) (n : Q) (hn : n ∈ normalizer (E : Set Q)) : MulAut E where
  toFun x := ⟨n * x * n⁻¹, (mem_normalizer_iff.mp hn x).mp x.2⟩
  invFun x := ⟨n⁻¹ * x * n, by
    have := (mem_normalizer_iff.mp ((normalizer (E : Set Q)).inv_mem hn) x).mp x.2
    simpa using this⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

@[simp] theorem conjAutOf_apply (E : Subgroup Q) (n : Q) (hn : n ∈ normalizer (E : Set Q))
    (x : E) : ((conjAutOf E n hn x : E) : Q) = n * x * n⁻¹ := rfl

/-- The homomorphism `N_Q(E) →* Aut E`. -/
def conjAutHom (E : Subgroup Q) : normalizer (E : Set Q) →* MulAut E where
  toFun n := conjAutOf E n n.2
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

@[simp] theorem conjAutHom_apply (E : Subgroup Q) (n : normalizer (E : Set Q)) (x : E) :
    ((conjAutHom E n x : E) : Q) = n * x * (n : Q)⁻¹ := rfl

end CFSG.LeanEval.Ore
