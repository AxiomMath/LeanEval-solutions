module

public import LeanEval.Ore.Sporadic.Fi23.RepWords
public import LeanEval.Ore.Sporadic.Fi23.RepWordsData
public import LeanEval.Ore.Sporadic.Fi23.AMatch

/-!
# Fi23: S2 (words conjugate to the frozen reps) and S4 (class data for `wordJ ∘ W`)
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 Asm Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The word in the generators (empty if none is tabulated) representing the ATLAS class `a`. -/
@[expose] def Wa (a : Fin 98) : List ℕ := Wd.getD a []
/-- The path code of the conjugating element used for the ATLAS class `a` (empty if none is tabulated). -/
@[expose] def Ca (a : Fin 98) : List PA := Cd.getD a []

/-- the base-point identity for class `sigma k` -/
@[expose] def baseOK (k : Fin 97) : Bool :=
  chkValid (Ca (sigma k)) &&
    (List.range 6).all fun j => Fi23Tab.fast.path.ev (Ca (sigma k)) (wordEv (Wa (sigma k)) j) ==
      Fi23Tab.fast.path.ev (cs k) (Fi23Tab.fast.path.ev (Ca (sigma k)) j)

/-- **DATA CHECK (kernel)**: the base-point identities, for all non-identity classes -/
theorem baseOK_all : (List.finRange 97).all baseOK = true := by
  decide +kernel

/-- The word for ATLAS class `0` is the empty word. -/
theorem Wa_zero : Wa 0 = [] := by decide +kernel

/-- **S2.** Each word is conjugate to the frozen representative of its class. -/
theorem repWords_conj : ∀ a : Fin 98, IsConj (wordJ (Wa a)) (repJ a) := by
  intro a
  by_cases ha : a = 0
  · subst ha
    rw [Wa_zero, repJ_zero]
    simp [wordJ]
  · obtain ⟨k, rfl⟩ := sigma_surj a ha
    rw [repJ_sigma]
    have h := List.all_eq_true.1 baseOK_all k (List.mem_finRange k)
    unfold baseOK at h
    rw [Bool.and_eq_true] at h
    refine conj_of_path k _ (Ca (sigma k)) (chkValid_sound h.1) ?_
    intro j hj
    exact beq_iff_eq.1 (List.all_eq_true.1 h.2 j (List.mem_range.2 hj))

end CFSG.LeanEval.Ore.Fi23S
