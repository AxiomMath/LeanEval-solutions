module

public import LeanEval.Ore.Sporadic.Fi24D.OrbitChk
public import LeanEval.Ore.Sporadic.Fi24D.Orbit21Data
public import LeanEval.Ore.Sporadic.Fi24D.NonConj39
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fi24-D: `6h ≁ 6j`

`C(6j)` (exact order 23328) has a regular orbit of 17497 points among the first BFS nodes in the
306936-point action; with the generators commuting with `rep 21`, the orbit gives
`17497 ≤ |C(rep 21)|`, above the fusion bound `17496` that would hold if `6h ~ 6j`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- The generating words for the orbit computation of class 21 use only the 26 letters. -/
theorem orb21_gens_lt : ∀ w ∈ orb21Gens, ∀ l ∈ w, l < 26 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- The orbit spanning-tree check for class 21 succeeds on the tabulated tree. -/
theorem orb21_chk_b : Nat.beq (chkN orb21Gens 305530 (unpackL 17496 orb21Pack)) 1 = true := by
  quickRfl

/-- the generators commute with `rep 21` -/
theorem orb21_comm : ∀ w ∈ orb21Gens, Commute (wordElt w) (rep 21) := by
  intro w hw
  have hl := orb21_gens_lt w hw
  unfold Commute SemiconjBy rep
  rw [← wordElt_append, ← wordElt_append]
  refine eq_of_ev ?_ ?_ ?_
  · intro l hl'
    rcases List.mem_append.1 hl' with hl' | hl'
    · exact hl l hl'
    · exact word_lt 21 l hl'
  · intro l hl'
    rcases List.mem_append.1 hl' with hl' | hl'
    · exact word_lt 21 l hl'
    · exact hl l hl'
  · revert w
    decide +kernel

/-- The centraliser of `rep 21` has order at least `17497`. -/
theorem card_cent_21 : 17497 ≤ Nat.card (Subgroup.centralizer {rep 21}) := by
  have h := chkN_sound orb21Gens orb21_gens_lt 305530 (unpackL 17496 orb21Pack) orb21_chk_b
    (Subgroup.centralizer {rep 21}) (fun w hw => by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact (orb21_comm w hw).symm.eq)
  have hlen := length_unpackL 17496 orb21Pack
  omega

/-- The representatives of classes 19 and 21 are not conjugate. -/
theorem nonconj_19_21 : ¬ IsConj (rep 19) (rep 21) := fun h =>
  nonconj_of_fusion_sum_L 21 19 (by decide +kernel) 17497 card_cent_21 (by decide +kernel) h.symm

end CFSG.LeanEval.Ore.Fi24D
