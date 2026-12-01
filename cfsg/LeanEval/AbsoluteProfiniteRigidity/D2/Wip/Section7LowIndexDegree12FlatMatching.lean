module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexFrontierStates

@[expose] public section

/-!
# Kernel-friendly degree-twelve terminal matchings

The frontier search constructs an involution as a product of disjoint swaps.
Repeatedly applying that product while checking a terminal cube creates deeply
nested reduction terms.  The same matching is represented here by a short
first-match lookup.  Every generated frontier datum proves equality with this
flat representation coordinate by coordinate.
-/

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveMatchingFunction :
    List (Fin 12 × Fin 12) → Fin 12 → Fin 12
  | [], i => i
  | (a, b) :: pairs, i =>
      let j := degreeTwelveMatchingFunction pairs i
      if j = a then b else if j = b then a else j

def degreeTwelveSwapProduct :
    List (Fin 12 × Fin 12) → Equiv.Perm (Fin 12)
  | [] => 1
  | (a, b) :: pairs => Equiv.swap a b * degreeTwelveSwapProduct pairs

theorem degreeTwelveMatchingFunction_eq_swapProduct_apply
    (pairs : List (Fin 12 × Fin 12)) (i : Fin 12) :
    degreeTwelveMatchingFunction pairs i =
      degreeTwelveSwapProduct pairs i := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      rcases pair with ⟨a, b⟩
      simp only [degreeTwelveMatchingFunction, degreeTwelveSwapProduct,
        Equiv.Perm.mul_apply, ih]
      rw [Equiv.swap_apply_def]

def degreeTwelveMatchingEquiv
    (pairs : List (Fin 12 × Fin 12))
    (h : Function.Involutive (degreeTwelveMatchingFunction pairs)) :
    Equiv.Perm (Fin 12) where
  toFun := degreeTwelveMatchingFunction pairs
  invFun := degreeTwelveMatchingFunction pairs
  left_inv := h
  right_inv := h

def degreeTwelveTableEquiv
    (values : Fin 12 → Fin 12)
    (h : Function.Involutive values) :
    Equiv.Perm (Fin 12) where
  toFun := values
  invFun := values
  left_inv := h
  right_inv := h

def degreeTwelveFirstMatchFunction :
    List (Fin 12 × Fin 12) → Fin 12 → Fin 12
  | [], i => i
  | (a, b) :: pairs, i =>
      if i = a then b else if i = b then a else
        degreeTwelveFirstMatchFunction pairs i

def degreeTwelveFirstMatchEquiv
    (pairs : List (Fin 12 × Fin 12))
    (h : Function.Involutive (degreeTwelveFirstMatchFunction pairs)) :
    Equiv.Perm (Fin 12) where
  toFun := degreeTwelveFirstMatchFunction pairs
  invFun := degreeTwelveFirstMatchFunction pairs
  left_inv := h
  right_inv := h

theorem degreeTwelveMatchingEquiv_eq_swapProduct
    (pairs : List (Fin 12 × Fin 12))
    (h : Function.Involutive (degreeTwelveMatchingFunction pairs)) :
    degreeTwelveMatchingEquiv pairs h = degreeTwelveSwapProduct pairs := by
  apply Equiv.ext
  exact degreeTwelveMatchingFunction_eq_swapProduct_apply pairs

end


end Submission.Section7LowIndexSearch
