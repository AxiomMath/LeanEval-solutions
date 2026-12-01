module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Perm

/-!
# The eight generator permutations are words in `A = p₃ p₂`, `B = p₀ p₄ p₁ p₃`

GAP convention: the word `[l₁, …, l_m]` applies `l₁` first, i.e. it is the product `l_m * ⋯ * l₁`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

/-- `A`. -/
def permA : Equiv.Perm (Fin 819) := permOf 3 * permOf 2

/-- `B`. -/
def permB : Equiv.Perm (Fin 819) := permOf 0 * permOf 4 * permOf 1 * permOf 3

theorem permOf_mul_self (k : Fin 8) : permOf k * permOf k = 1 :=
  Equiv.ext fun i => permFun_involutive k i

theorem permOf_inv (k : Fin 8) : (permOf k)⁻¹ = permOf k :=
  inv_eq_of_mul_eq_one_right (permOf_mul_self k)

/-- Letters `1 = A`, `2 = B`, `-1 = A⁻¹`, `-2 = B⁻¹`. -/
def letterPerm (l : ℤ) : Equiv.Perm (Fin 819) :=
  if l = 1 then permA else if l = 2 then permB else if l = -1 then permA⁻¹ else permB⁻¹

/-- The letter as a list of involutions (first entry leftmost in the product). -/
def letterList (l : ℤ) : List (Fin 8) :=
  if l = 1 then [3, 2] else if l = 2 then [0, 4, 1, 3] else if l = -1 then [2, 3] else [3, 1, 4, 0]

/-- The product `l_m * ⋯ * l₁` of the word `[l₁, …, l_m]`. -/
def wordPerm (w : List ℤ) : Equiv.Perm (Fin 819) := (w.reverse.map letterPerm).prod

theorem letterPerm_eq (l : ℤ) : letterPerm l = ((letterList l).map permOf).prod := by
  unfold letterPerm letterList
  split_ifs
  · simp [permA]
  · simp [permB, mul_assoc]
  · simp [permA, mul_inv_rev, permOf_inv]
  · simp [permB, mul_inv_rev, permOf_inv, mul_assoc]

theorem wordPerm_eq (w : List ℤ) :
    wordPerm w = (((w.reverse).flatMap letterList).map permOf).prod := by
  unfold wordPerm
  generalize w.reverse = v
  induction v with
  | nil => simp
  | cons l v ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih, letterPerm_eq]

/-- Evaluate a word of involutions on a point. -/
def evalIdx (L : List (Fin 8)) (i : Fin 819) : Fin 819 := L.foldr (fun k j => permOf k j) i

theorem prod_apply_eq_evalIdx (L : List (Fin 8)) (i : Fin 819) :
    (L.map permOf).prod i = evalIdx L i := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, evalIdx, List.foldr_cons] at ih ⊢
    rw [ih]

theorem permOf_eq_of_eval (k : Fin 8) (L : List (Fin 8))
    (h : ∀ i : Fin 819, evalIdx L i = permOf k i) : permOf k = (L.map permOf).prod :=
  Equiv.ext fun i => by rw [prod_apply_eq_evalIdx]; exact (h i).symm

end CFSG.LeanEval.Ore.TrialityD4Cert2
