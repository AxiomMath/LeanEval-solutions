module

public import LeanEval.Ore.Sporadic.HS.Lib
public import LeanEval.Ore.Sporadic.HS.ClassData

/-!
# HS: class representatives as commutator words, and their search counts
-/

public section

namespace CFSG.LeanEval.Ore.HS

attribute [local instance] commutatorElement

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

@[expose] def repP (k : ℕ) : List ℕ × List ℕ := CWL.getD k ([], [])

@[expose] def repW (k : ℕ) : List ℕ := cwWord (repP k)

@[expose] noncomputable def repG (k : ℕ) : G0 := gOf (repW k)

@[expose] def repTE (k : ℕ) : TE := wordTE (repW k)

theorem act_repG (k : ℕ) : Act (repG k) (repTE k).F :=
  (wordTE_act genGrp genTE_act (repW k)).1

theorem repG_comm (k : ℕ) : repG k = ⁅gOf (repP k).1, gOf (repP k).2⁆ := gOf_cw (repP k)

/-- Count of the pruned search for the self-centraliser of class `k`, on root chunk `c`. -/
@[expose] def chunkCnt (k c : ℕ) : ℕ :=
  rootCnt (prsSelf (repTE k).F) (chunkL ELS0 100 c)

/-- Count of the pruned pair search (transporter from class `a` to class `b`). -/
@[expose] def pairCnt (a b : ℕ) : ℕ :=
  rootCnt (prsPair (repTE a).F (repTE b).F ((POL.getD a []).getD b 0)) ELS0

end CFSG.LeanEval.Ore.HS
