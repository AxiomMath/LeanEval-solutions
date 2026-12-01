module

public import LeanEval.Ore.Sporadic.B.Wire
public import LeanEval.Ore.Sporadic.Local.BA.AssembleKB

/-!
# B re-plan E1, final wiring: `∀ g ∈ KB, g ∈ commutatorSet B`

The 19 classes of 2-power order come from `Wire.cls`; the other 41 classes of `Co2` are supplied as data
`KClass i` (same interface as `Extra.C<p>`: a commutator word, `covered`, and `theta_conj` against
`evalWord (translate (co2RepWord i))` of the frozen Co2 export).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M CFSG.LeanEval.Ore.Sporadic.Local

/-- per-class data for a class of `Co2` of non-2-power order -/
structure KClass (i : Fin 60) where
  x : SW 2
  y : SW 2
  covered : ∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC x y) * v ∈ commutatorSet NativeSporadic.B
  hconj : ∃ h : xdataB'.eval (XData.wordC x y) ∈ CFSG.Monster.B.KB,
    IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord i)))

/-- **E1.** Every element of `KB` is a commutator of `B`. -/
theorem hKB_final
    (hrep : ∀ i : Fin 60, co2Rep i = evalWord (translate (co2RepWord i)))
    (E : ∀ i : Fin 60, ¬ (∃ k : ℕ, co2RepOrder i = 2 ^ k) → KClass i) :
    ∀ g : CFSG.Monster.B.KB, (g : NativeSporadic.B) ∈ commutatorSet NativeSporadic.B := by
  classical
  refine hKB_of_classes ⟨co2Rep, co2RepOrder, co2_conj_cover, co2Rep_orderOf⟩
    (fun i => if h : ∃ k : ℕ, co2RepOrder i = 2 ^ k then xs i.val else (E i h).x)
    (fun i => if h : ∃ k : ℕ, co2RepOrder i = 2 ^ k then ys i.val else (E i h).y) ?_ ?_
  · intro i
    by_cases h : ∃ k : ℕ, co2RepOrder i = 2 ^ k
    · simp only [h, dite_true]
      obtain ⟨-, hm, hc⟩ := cls i h
      refine ⟨hm, ?_⟩
      show IsConj _ (co2Rep i)
      rw [hrep]; exact hc
    · simp only [h, dite_false]
      obtain ⟨hm, hc⟩ := (E i h).hconj
      refine ⟨hm, ?_⟩
      show IsConj _ (co2Rep i)
      rw [hrep]; exact hc
  · intro i v hv
    by_cases h : ∃ k : ℕ, co2RepOrder i = 2 ^ k
    · simp only [h, dite_true]
      exact (cls i h).1 v hv
    · simp only [h, dite_false]
      exact (E i h).covered v hv

end CFSG.LeanEval.Ore.Sporadic.B.Extra
