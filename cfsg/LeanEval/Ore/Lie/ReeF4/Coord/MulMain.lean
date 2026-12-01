module

public import LeanEval.Ore.Lie.ReeF4.Coord.MulLaw

/-!
# `sylowVec x * sylowVec y = sylowVec (mulCoord x y)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
theorem sylowVec_eq_wordEval' (z : Fin 12 → K) :
    sylowVec m K z = wordEval K
      (coordVal m (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11))
      sylowWord := sylowV_eq_wordEval _ _ _ _ _ _ _ _ _ _ _ _

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem coordVal_eq_xiOf (x : Fin 12 → K) (y : Fin 12 → K) (i : ℕ) (hi : i < 24) :
    coordVal m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) i =
      xiOf m x y i := by
  interval_cases i <;> simp [coordVal, xiOf, show ∀ n : ℕ, n < 12 → True from fun _ _ => trivial]

theorem coordVal_eq_xiOf' (x : Fin 12 → K) (y : Fin 12 → K) (i : ℕ) (hi : i < 24) :
    coordVal m (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8) (y 9) (y 10) (y 11) i =
      xiOf m x y (i + 24) := by
  interval_cases i <;> simp [coordVal, xiOf]

theorem sylowVec_mul (x y : Fin 12 → K) :
    sylowVec m K x * sylowVec m K y = sylowVec m K (mulCoord m x y) := by
  obtain ⟨σ, hσ, hσσ⟩ := exists_sigma hK
  obtain ⟨t1, t3⟩ := xiOf_twist hK x y
  set ξ := xiOf m x y with hξ
  set z := mulCoord m x y with hz
  -- left side
  have hx : sylowVec m K x = wordEval K ξ sylowWord :=
    (sylowVec_eq_wordEval' x).trans
      (wordEval_congr_below (fun i hi => coordVal_eq_xiOf hK x y i hi) sylowWord_vars)
  have hy : sylowVec m K y = wordEval K (fun i => ξ (i + 24)) sylowWord :=
    (sylowVec_eq_wordEval' y).trans
      (wordEval_congr_below (fun i hi => coordVal_eq_xiOf' hK x y i hi) sylowWord_vars)
  have hL : sylowVec m K x * sylowVec m K y = wordEval K ξ (sylowWord ++ shiftWord 24 sylowWord) := by
    rw [wordEval_append, wordEval_shiftWord, hx, hy]
  rw [hL, wordEval_of_collectCheck mulT_check ξ, sylowVec_eq_wordEval',
    wordEval_of_collectCheck sylowT_check]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
  congr 1
  -- polynomial identity
  set ζ : ℕ → K := fun j => polyEval ξ (substOf mulZsubst j) with hζ
  have h1 : polyEval ξ (mulT.getD i []) = polyEval ζ (sylowT.getD i []) := by
    rw [← mulSubst_check i, polyEval_polySubst]
  rw [h1]
  refine polyEval_congr fun mo hmo j hj => ?_
  have hj24 : j < 24 := by
    have := sylowT_vars i
    simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at this
    exact this mo hmo j hj
  simp only [hζ]
  rw [substOf_mulZ ⟨j, hj24⟩]
  show polyEval ξ (mulZ.getD j []) = _
  have hkey : ∀ k : Fin 12, polyEval ξ (mulZ.getD (k + 12) []) =
      largeReeSigma m (polyEval ξ (mulZ.getD k [])) := by
    intro k
    rw [← mulSigma_check k, polyEval_sigma4 σ hσσ ξ (fun i hi => (t1 i hi).trans (hσ _).symm)
      (fun i hi => (t3 i hi).trans (hσ _).symm) (mulZ_vars ⟨k, by omega⟩), hσ]
  have hcv : ∀ k : Fin 12, coordVal m (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)
      (z 10) (z 11) (k + 12) = largeReeSigma m (z k) := by
    intro k; fin_cases k <;> simp [coordVal]
  by_cases hj12 : j < 12
  · simp only [hz, mulCoord, hξ]
    interval_cases j <;> simp [coordVal]
  · obtain ⟨k, hk⟩ : ∃ k : Fin 12, j = k + 12 := ⟨⟨j - 12, by omega⟩, by simp; omega⟩
    subst hk
    rw [hkey k, hcv k]
    rfl

end CFSG.LeanEval.Ore.Ree4
