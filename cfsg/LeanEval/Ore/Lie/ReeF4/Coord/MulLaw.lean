module

public import LeanEval.Ore.Lie.ReeF4.Coord.Mul

/-!
# The multiplication law `sylowVec x * sylowVec y = sylowVec (mulCoord x y)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

instance : CharP K 2 := inferInstanceAs (CharP K ReeTag.F4.prime)

/-- Valuation of the 48 variables from two coordinate vectors. -/
@[expose] def xiOf (m : ℕ) (x y : Fin 12 → K) (i : ℕ) : K :=
  if h : i < 12 then x ⟨i, h⟩
  else if h : i < 24 then largeReeSigma m (x ⟨i - 12, by omega⟩)
  else if h : i < 36 then y ⟨i - 24, by omega⟩
  else if h : i < 48 then largeReeSigma m (y ⟨i - 36, by omega⟩) else 0

/-- Coordinates of the product. -/
@[expose] def mulCoord (m : ℕ) (x y : Fin 12 → K) (k : Fin 12) : K :=
  polyEval (xiOf m x y) (mulZ.getD k [])

theorem polyEval_shiftPoly (k : ℕ) (ξ : ℕ → K) (p : Poly) :
    polyEval ξ (shiftPoly k p) = polyEval (fun i => ξ (i + k)) p := by
  induction p with
  | nil => simp [shiftPoly, polyEval_nil]
  | cons mo p ih =>
    simp only [shiftPoly, List.map_cons] at ih ⊢
    rw [polyEval_cons, polyEval_cons, ih]
    congr 1
    induction mo with
    | nil => rfl
    | cons a mo ih' => simp only [List.map_cons, monoEval_cons, ih']

theorem wordEval_shiftWord (ξ : ℕ → K) (w : Word) :
    wordEval K ξ (shiftWord 24 w) = wordEval K (fun i => ξ (i + 24)) w := by
  induction w with
  | nil => simp [shiftWord, wordEval_nil]
  | cons f w ih =>
    simp only [shiftWord, List.map_cons] at ih ⊢
    rw [wordEval_cons, wordEval_cons, ih, polyEval_shiftPoly]

theorem polyEval_sigma4 (σ : K →+* K) (hσ : ∀ c, σ (σ c) = c ^ 2) (ξ : ℕ → K)
    (h1 : ∀ i < 12, ξ (i + 12) = σ (ξ i)) (h3 : ∀ i < 12, ξ (i + 36) = σ (ξ (i + 24)))
    {p : Poly} (hp : varsBelow 48 p = true) :
    polyEval ξ (polySubst sigmaVar4 p) = σ (polyEval ξ p) := by
  rw [polyEval_polySubst, map_polyEval]
  refine polyEval_congr fun mo hmo i hi => ?_
  have hi' : i < 48 := by
    simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at hp
    exact hp mo hmo i hi
  unfold sigmaVar4
  by_cases a : i < 12
  · simp only [a, if_true, polyEval, monoEval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    exact h1 i a
  by_cases b : i < 24
  · simp only [a, b, if_false, if_true, polyEval, monoEval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    have e : ξ i = σ (ξ (i - 12)) := by
      have := h1 (i - 12) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
    rw [e, hσ, sq]
  by_cases c : i < 36
  · simp only [a, b, c, if_false, if_true, polyEval, monoEval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    have := h3 (i - 24) (by omega)
    rwa [show i - 24 + 36 = i + 12 by omega, show i - 24 + 24 = i by omega] at this
  · simp only [a, b, c, if_false, polyEval, monoEval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    have e : ξ i = σ (ξ (i - 12)) := by
      have := h3 (i - 36) (by omega)
      rwa [show i - 36 + 36 = i by omega, show i - 36 + 24 = i - 12 by omega] at this
    rw [e, hσ, sq]

theorem substOf_mulZ : ∀ j : Fin 24, substOf mulZsubst j = mulZ.getD j [] := by
  decide +kernel

theorem sylowWord_vars : ∀ f ∈ sylowWord, varsBelow 24 f.2 = true := by
  decide +kernel

theorem wordEval_congr_below {ξ ξ' : ℕ → K} (h : ∀ i < 24, ξ i = ξ' i) {w : Word}
    (hw : ∀ f ∈ w, varsBelow 24 f.2 = true) : wordEval K ξ w = wordEval K ξ' w := by
  induction w with
  | nil => rw [wordEval_nil, wordEval_nil]
  | cons f w ih =>
    rw [wordEval_cons, wordEval_cons, ih (fun g hg => hw g (List.mem_cons_of_mem _ hg))]
    congr 2
    refine polyEval_congr fun mo hmo i hi => h i ?_
    have := hw f List.mem_cons_self
    simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at this
    exact this mo hmo i hi

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem xiOf_twist (x y : Fin 12 → K) :
    (∀ i < 12, xiOf m x y (i + 12) = largeReeSigma m (xiOf m x y i)) ∧
      ∀ i < 12, xiOf m x y (i + 36) = largeReeSigma m (xiOf m x y (i + 24)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [xiOf, hi, dif_pos, show ¬ (i + 12 < 12) by omega, show i + 12 < 24 by omega,
      dif_neg, not_false_eq_true, Nat.add_sub_cancel]
  · simp only [xiOf, show ¬ (i + 36 < 12) by omega, show ¬ (i + 36 < 24) by omega,
      show ¬ (i + 36 < 36) by omega, show ¬ (i + 24 < 12) by omega, show ¬ (i + 24 < 24) by omega,
      show i + 24 < 36 by omega, show i + 36 < 48 by omega, dif_neg, dif_pos, not_false_eq_true,
      Nat.add_sub_cancel, show i + 36 - 36 = i by omega, show i + 24 - 24 = i by omega]

end CFSG.LeanEval.Ore.Ree4
