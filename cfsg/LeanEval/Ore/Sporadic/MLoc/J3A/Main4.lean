module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main3
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp

/-!
# J3A: the reduction of the J-side conjugacy statements to equalities of chain words
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.Sporadic.Bridge CFSG.LeanEval.Ore.Fi24D

/-- the chain word of the product of the `kmJ`'s in `v` -/
@[expose] def vchain (v : List (ℕ × Bool)) : List ℕ :=
  v.flatMap fun p => if p.2 then imgW.getD p.1 [] else invW (imgW.getD p.1 [])

/-- the chain word of the J-element `yJ y` -/
@[expose] def ychain (y : List ℕ) : List ℕ := vchain (kmSchreier (kmOfY y))

theorem wordProd_chain (v : List (ℕ × Bool)) (hv : ∀ p ∈ v, p.1 < 11) :
    wordProd kmJ v = wordElt (vchain v) := by
  induction v with
  | nil => rw [vchain, List.flatMap_nil, wordElt_nil]; rfl
  | cons p v ih =>
    have e2 : vchain (p :: v) =
        (if p.2 then imgW.getD p.1 [] else invW (imgW.getD p.1 [])) ++ vchain v := by
      unfold vchain; rw [List.flatMap_cons]
    have e3 : wordProd kmJ (p :: v) = wordProd kmJ [p] * wordProd kmJ v :=
      km_wordProd_append kmJ [p] v
    rw [e3, ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)), e2, wordElt_append]
    refine congrArg (· * wordElt (vchain v)) ?_
    obtain ⟨k, b⟩ := p
    have hk : k < 11 := hv (k, b) List.mem_cons_self
    cases b
    · simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Bool.false_eq_true, if_false]
      rw [wordElt_invW, kmJ_eq k hk]
    · simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        if_true]
      rw [kmJ_eq k hk]

theorem yJ_chain (y : List ℕ) (hl : y.length % 2 = 0) (hw : ∀ c ∈ y, c < 11) :
    yJ (yWordC y hl hw) = wordElt (ychain y) := by
  rw [yJ_word y hl hw, ychain]
  refine wordProd_chain _ (fun p hp => ?_)
  exact kmSchreier_lt (kmOfY y) (kmOfY_lt y) p hp

/-- **Reduction.**  The J-side conjugacy statement follows from an equality of chain words. -/
theorem conj_of_wordEq (i : Fin 108) (cw : List ℕ) (y : List ℕ) (hl : y.length % 2 = 0)
    (hw : ∀ c ∈ y, c < 11)
    (h : wordElt (cw ++ word i ++ invW cw) = wordElt (ychain y)) :
    ∃ c : J, c * rep i * c⁻¹ = yJ (yWordC y hl hw) := by
  refine ⟨wordElt cw, ?_⟩
  rw [yJ_chain y hl hw, ← h, wordElt_append, wordElt_append, wordElt_invW]
  rfl

end CFSG.LeanEval.Ore.J3A
