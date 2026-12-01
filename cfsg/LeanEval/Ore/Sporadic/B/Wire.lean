module

public import LeanEval.Ore.Sporadic.B.ExtraC1
public import LeanEval.Ore.Sporadic.B.ExtraC2
public import LeanEval.Ore.Sporadic.B.ExtraC3
public import LeanEval.Ore.Sporadic.B.ExtraC4
public import LeanEval.Ore.Sporadic.B.ExtraC5
public import LeanEval.Ore.Sporadic.B.ExtraC6
public import LeanEval.Ore.Sporadic.B.ExtraC7
public import LeanEval.Ore.Sporadic.B.ExtraC8
public import LeanEval.Ore.Sporadic.B.ExtraC9
public import LeanEval.Ore.Sporadic.B.ExtraC10
public import LeanEval.Ore.Sporadic.B.ExtraC11
public import LeanEval.Ore.Sporadic.B.ExtraC12
public import LeanEval.Ore.Sporadic.B.ExtraC13
public import LeanEval.Ore.Sporadic.B.ExtraC14
public import LeanEval.Ore.Sporadic.B.ExtraC15
public import LeanEval.Ore.Sporadic.B.ExtraC16
public import LeanEval.Ore.Sporadic.B.ExtraC17
public import LeanEval.Ore.Sporadic.B.ExtraC18
public import LeanEval.Ore.Sporadic.B.ExtraC19
public import LeanEval.Ore.Sporadic.B.ExtraC2Conj
public import LeanEval.Ore.Sporadic.B.ExtraC3Conj
public import LeanEval.Ore.Sporadic.B.ExtraC4Conj
public import LeanEval.Ore.Sporadic.B.ExtraC5Conj
public import LeanEval.Ore.Sporadic.B.ExtraC6Conj
public import LeanEval.Ore.Sporadic.B.ExtraC7Conj
public import LeanEval.Ore.Sporadic.B.ExtraC8Conj
public import LeanEval.Ore.Sporadic.B.ExtraC9Conj
public import LeanEval.Ore.Sporadic.B.ExtraC10Conj
public import LeanEval.Ore.Sporadic.B.ExtraC11Conj
public import LeanEval.Ore.Sporadic.B.ExtraC12Conj
public import LeanEval.Ore.Sporadic.B.ExtraC13Conj
public import LeanEval.Ore.Sporadic.B.ExtraC14Conj
public import LeanEval.Ore.Sporadic.B.ExtraC15Conj
public import LeanEval.Ore.Sporadic.B.ExtraC16Conj
public import LeanEval.Ore.Sporadic.B.ExtraC17Conj
public import LeanEval.Ore.Sporadic.B.ExtraC18Conj
public import LeanEval.Ore.Sporadic.B.ExtraC19Conj
public import LeanEval.Ore.Sporadic.Local.BA.Assemble
public import LeanEval.Ore.Sporadic.Co2.Export

/-!
# B piece A, wiring: every 2-element of the Baby Monster is a commutator

`B_two_elements_final` instantiates `BA.B_two_elements` with the Co2 export (`Co2M.co2Rep` etc.) and the 19
per-class certificates `Extra.C<p>` (`covered`, `theta_conj`).  The only inputs that are not proved here are
the Co2 export facts (sorried in `Co2/Export.lean`) and the bridge `hrep` from `co2Rep` to seed words.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Co2M

/-- Co2 seed letters (`0 = a`, `1 = b`) to the letter codes of `evalWord` (`0 = A`, `2 = B`) -/
@[expose] def translate (w : List ℕ) : List ℕ := w.map fun a => if a = 0 then 0 else 2

/-- the words chosen for the 2-classes (the identity class uses the empty words) -/
@[expose] def xs : ℕ → SW 2
  | 3 => C3.x
  | 4 => C7.x
  | 5 => C8.x
  | 6 => C11.x
  | 7 => C5.x
  | 8 => C2.x
  | 9 => C9.x
  | 10 => C10.x
  | 11 => C4.x
  | 12 => C14.x
  | 29 => C6.x
  | 31 => C13.x
  | 32 => C19.x
  | 39 => C12.x
  | 40 => C16.x
  | 46 => C17.x
  | 55 => C15.x
  | 56 => C18.x
  | _ => []

@[expose] def ys : ℕ → SW 2
  | 3 => C3.y
  | 4 => C7.y
  | 5 => C8.y
  | 6 => C11.y
  | 7 => C5.y
  | 8 => C2.y
  | 9 => C9.y
  | 10 => C10.y
  | 11 => C4.y
  | 12 => C14.y
  | 29 => C6.y
  | 31 => C13.y
  | 32 => C19.y
  | 39 => C12.y
  | 40 => C16.y
  | 46 => C17.y
  | 55 => C15.y
  | 56 => C18.y
  | _ => []

/-- If the representative of the `i`th Co2 class has 2-power order, then `i` belongs to an explicit
finite list of indices. -/
theorem idx_cases (i : Fin 60) (h : ∃ k : ℕ, co2RepOrder i = 2 ^ k) :
    i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 46 ∨ i.val = 55 ∨ i.val = 56 := by
  have h2 : 2 ^ (co2RepOrder i).log2 = co2RepOrder i := by
    obtain ⟨k, hk⟩ := h
    rw [hk, Nat.log2_two_pow]
  clear h
  revert i
  decide +kernel

@[expose] def tw3 : List ℕ := [2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 3, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 1, 3, 3, 3, 1, 2, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2, 0]

theorem fix3 : IsConj (evalWord C3.repW) (evalWord (translate (co2RepWord ⟨3, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw3, ?_⟩
  have e : evalWord tw3 * evalWord C3.repW * (evalWord tw3)⁻¹ =
      evalWord (tw3 ++ C3.repW ++ invW tw3) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls3 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C3.x C3.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C3.x C3.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨3, by norm_num⟩))) :=
  ⟨C3.covered, eval_mem _, C3.theta_conj.trans fix3⟩

@[expose] def tw4 : List ℕ := [3, 1, 2, 2, 1, 3, 3, 1, 2, 2, 1, 3, 1, 3, 1, 2, 1, 2, 2, 0, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 2, 2, 1, 3, 1, 2, 2, 0, 3, 3, 0, 2, 2, 0, 3, 0, 3, 3, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 3, 3, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 3, 1, 2, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 2, 1, 3]

theorem fix4 : IsConj (evalWord C7.repW) (evalWord (translate (co2RepWord ⟨4, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw4, ?_⟩
  have e : evalWord tw4 * evalWord C7.repW * (evalWord tw4)⁻¹ =
      evalWord (tw4 ++ C7.repW ++ invW tw4) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls4 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C7.x C7.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C7.x C7.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨4, by norm_num⟩))) :=
  ⟨C7.covered, eval_mem _, C7.theta_conj.trans fix4⟩

theorem cls5 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C8.x C8.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C8.x C8.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨5, by norm_num⟩))) := by
  refine ⟨C8.covered, eval_mem _, ?_⟩
  have h := C8.theta_conj
  have e : C8.repW = translate (co2RepWord ⟨5, by norm_num⟩) := by decide +kernel
  rw [e] at h
  exact h

theorem cls6 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C11.x C11.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C11.x C11.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨6, by norm_num⟩))) := by
  refine ⟨C11.covered, eval_mem _, ?_⟩
  have h := C11.theta_conj
  have e : C11.repW = translate (co2RepWord ⟨6, by norm_num⟩) := by decide +kernel
  rw [e] at h
  exact h

@[expose] def tw7 : List ℕ := [3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 3, 0, 2, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 3, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 2, 0, 3, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 1, 3, 1, 3, 3, 1, 2, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 3, 0, 2, 0, 3]

theorem fix7 : IsConj (evalWord C5.repW) (evalWord (translate (co2RepWord ⟨7, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw7, ?_⟩
  have e : evalWord tw7 * evalWord C5.repW * (evalWord tw7)⁻¹ =
      evalWord (tw7 ++ C5.repW ++ invW tw7) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls7 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C5.x C5.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C5.x C5.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨7, by norm_num⟩))) :=
  ⟨C5.covered, eval_mem _, C5.theta_conj.trans fix7⟩

@[expose] def tw8 : List ℕ := [0, 3, 0, 3, 0, 3, 3, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 3, 0, 2, 0, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 0, 2, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 3, 3, 3, 1, 2, 1, 2, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 2, 2, 0, 3, 0, 2, 0, 3, 3, 0, 2, 0, 3, 0, 2, 0]

theorem fix8 : IsConj (evalWord C2.repW) (evalWord (translate (co2RepWord ⟨8, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw8, ?_⟩
  have e : evalWord tw8 * evalWord C2.repW * (evalWord tw8)⁻¹ =
      evalWord (tw8 ++ C2.repW ++ invW tw8) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls8 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C2.x C2.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C2.x C2.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨8, by norm_num⟩))) :=
  ⟨C2.covered, eval_mem _, C2.theta_conj.trans fix8⟩

@[expose] def tw9 : List ℕ := [2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 3, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 0, 3, 3, 0, 2, 2, 0, 3, 0, 3, 3, 0, 2, 0, 3, 0, 2, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 1, 3, 3, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2, 0]

theorem fix9 : IsConj (evalWord C9.repW) (evalWord (translate (co2RepWord ⟨9, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw9, ?_⟩
  have e : evalWord tw9 * evalWord C9.repW * (evalWord tw9)⁻¹ =
      evalWord (tw9 ++ C9.repW ++ invW tw9) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls9 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C9.x C9.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C9.x C9.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨9, by norm_num⟩))) :=
  ⟨C9.covered, eval_mem _, C9.theta_conj.trans fix9⟩

@[expose] def tw10 : List ℕ := [3, 3, 1, 2, 2, 1, 2, 2, 1, 3, 3, 1, 3, 3, 0, 2, 0, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 3, 1, 3, 3, 1, 2, 0, 3, 0, 3, 0, 3, 0, 2, 0, 3, 3, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 3, 0, 2, 0, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 1, 3, 3, 3, 1, 2, 2, 1, 3, 3, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 0, 3, 0, 3, 0, 2, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2]

theorem fix10 : IsConj (evalWord C10.repW) (evalWord (translate (co2RepWord ⟨10, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw10, ?_⟩
  have e : evalWord tw10 * evalWord C10.repW * (evalWord tw10)⁻¹ =
      evalWord (tw10 ++ C10.repW ++ invW tw10) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls10 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C10.x C10.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C10.x C10.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨10, by norm_num⟩))) :=
  ⟨C10.covered, eval_mem _, C10.theta_conj.trans fix10⟩

@[expose] def tw11 : List ℕ := [2, 2, 0, 2, 2, 0, 3, 3, 0, 3, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 3, 3, 0, 2, 0, 3, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 0, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 3, 3, 3, 0, 2, 2, 1, 3, 1, 2, 2, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 2, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 2, 2, 1, 3, 0]

theorem fix11 : IsConj (evalWord C4.repW) (evalWord (translate (co2RepWord ⟨11, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw11, ?_⟩
  have e : evalWord tw11 * evalWord C4.repW * (evalWord tw11)⁻¹ =
      evalWord (tw11 ++ C4.repW ++ invW tw11) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls11 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C4.x C4.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C4.x C4.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨11, by norm_num⟩))) :=
  ⟨C4.covered, eval_mem _, C4.theta_conj.trans fix11⟩

@[expose] def tw12 : List ℕ := [2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 3, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 2, 2, 2, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 3, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 1, 3, 3, 1, 3, 1, 2, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2, 0, 2, 0, 3]

theorem fix12 : IsConj (evalWord C14.repW) (evalWord (translate (co2RepWord ⟨12, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw12, ?_⟩
  have e : evalWord tw12 * evalWord C14.repW * (evalWord tw12)⁻¹ =
      evalWord (tw12 ++ C14.repW ++ invW tw12) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls12 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C14.x C14.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C14.x C14.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨12, by norm_num⟩))) :=
  ⟨C14.covered, eval_mem _, C14.theta_conj.trans fix12⟩

@[expose] def tw29 : List ℕ := [1, 2, 1, 3, 3, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 0, 3, 3, 1, 2, 2, 0, 3, 3, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 3, 3, 0, 2, 0, 2, 1, 2, 0, 2, 2, 0, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 1, 3, 3, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 3, 3, 1, 2, 1, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 1, 3, 1, 3, 3, 1, 1, 3, 3, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 3, 3, 1, 3, 3, 3]

theorem fix29 : IsConj (evalWord C6.repW) (evalWord (translate (co2RepWord ⟨29, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw29, ?_⟩
  have e : evalWord tw29 * evalWord C6.repW * (evalWord tw29)⁻¹ =
      evalWord (tw29 ++ C6.repW ++ invW tw29) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls29 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C6.x C6.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C6.x C6.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨29, by norm_num⟩))) :=
  ⟨C6.covered, eval_mem _, C6.theta_conj.trans fix29⟩

@[expose] def tw31 : List ℕ := [1, 2, 0, 3, 0, 2, 0, 3, 3, 0, 2, 0, 3, 0, 2, 2, 2, 0, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 1, 3, 1, 3, 3, 1, 3, 3, 0, 2, 2, 0, 3, 0, 3, 3, 0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 1, 2, 1, 3, 1, 3, 0, 2, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 1, 3, 3, 1, 3, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3]

theorem fix31 : IsConj (evalWord C13.repW) (evalWord (translate (co2RepWord ⟨31, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw31, ?_⟩
  have e : evalWord tw31 * evalWord C13.repW * (evalWord tw31)⁻¹ =
      evalWord (tw31 ++ C13.repW ++ invW tw31) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls31 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C13.x C13.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C13.x C13.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨31, by norm_num⟩))) :=
  ⟨C13.covered, eval_mem _, C13.theta_conj.trans fix31⟩

@[expose] def tw32 : List ℕ := [2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 3, 3, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 0, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 3, 3, 3, 0, 2, 2, 1, 3, 1, 2, 2, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 0, 3, 1, 2, 2, 1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 2, 0, 3, 3, 0, 2]

theorem fix32 : IsConj (evalWord C19.repW) (evalWord (translate (co2RepWord ⟨32, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw32, ?_⟩
  have e : evalWord tw32 * evalWord C19.repW * (evalWord tw32)⁻¹ =
      evalWord (tw32 ++ C19.repW ++ invW tw32) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls32 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C19.x C19.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C19.x C19.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨32, by norm_num⟩))) :=
  ⟨C19.covered, eval_mem _, C19.theta_conj.trans fix32⟩

@[expose] def tw39 : List ℕ := [1, 3, 1, 2, 2, 1, 3, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 3, 3, 0, 2, 1, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 0, 3, 3, 0, 2, 0, 3, 3, 1, 2, 2, 1, 3, 1, 2, 2, 0, 3, 3, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 3, 0, 2, 0, 3, 3, 1, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 3, 3, 1, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 1, 3, 3, 3, 3, 1, 2, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 1, 3, 3, 3, 3, 1, 2, 1, 3, 1, 3, 3, 3, 3, 3, 1, 3, 3, 1, 3, 1, 3, 3, 1, 2, 1, 3, 3, 3, 1, 3, 3]

theorem fix39 : IsConj (evalWord C12.repW) (evalWord (translate (co2RepWord ⟨39, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw39, ?_⟩
  have e : evalWord tw39 * evalWord C12.repW * (evalWord tw39)⁻¹ =
      evalWord (tw39 ++ C12.repW ++ invW tw39) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls39 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C12.x C12.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C12.x C12.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨39, by norm_num⟩))) :=
  ⟨C12.covered, eval_mem _, C12.theta_conj.trans fix39⟩

@[expose] def tw40 : List ℕ := [0, 2, 0, 3, 3, 0, 3, 0, 3, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 3, 0, 2, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 2, 1, 3, 3, 1, 2, 2, 1, 3, 3, 3, 1, 2, 1, 2, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 3, 1, 2, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 2, 2, 1, 3]

theorem fix40 : IsConj (evalWord C16.repW) (evalWord (translate (co2RepWord ⟨40, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw40, ?_⟩
  have e : evalWord tw40 * evalWord C16.repW * (evalWord tw40)⁻¹ =
      evalWord (tw40 ++ C16.repW ++ invW tw40) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls40 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C16.x C16.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C16.x C16.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨40, by norm_num⟩))) :=
  ⟨C16.covered, eval_mem _, C16.theta_conj.trans fix40⟩

theorem cls46 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C17.x C17.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C17.x C17.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨46, by norm_num⟩))) := by
  refine ⟨C17.covered, eval_mem _, ?_⟩
  have h := C17.theta_conj
  have e : C17.repW = translate (co2RepWord ⟨46, by norm_num⟩) := by decide +kernel
  rw [e] at h
  exact h

@[expose] def tw55 : List ℕ := [2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 3, 1, 3, 3, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 3, 3, 0, 2, 2, 0, 3, 3, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 1, 3, 3, 0, 3, 0, 2, 2, 0, 3, 0, 3, 0, 2]

theorem fix55 : IsConj (evalWord C15.repW) (evalWord (translate (co2RepWord ⟨55, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw55, ?_⟩
  have e : evalWord tw55 * evalWord C15.repW * (evalWord tw55)⁻¹ =
      evalWord (tw55 ++ C15.repW ++ invW tw55) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls55 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C15.x C15.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C15.x C15.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨55, by norm_num⟩))) :=
  ⟨C15.covered, eval_mem _, C15.theta_conj.trans fix55⟩

@[expose] def tw56 : List ℕ := [2, 0, 3, 0, 2, 0, 2, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 3, 1, 3, 3, 1, 3, 3, 1, 3, 0, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 3, 3, 0, 3, 0, 2, 2, 1, 3, 3, 1, 3, 3, 1, 2, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 3, 1, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 3, 0, 3, 0, 2]

theorem fix56 : IsConj (evalWord C18.repW) (evalWord (translate (co2RepWord ⟨56, by norm_num⟩))) := by
  refine isConj_iff.2 ⟨evalWord tw56, ?_⟩
  have e : evalWord tw56 * evalWord C18.repW * (evalWord tw56)⁻¹ =
      evalWord (tw56 ++ C18.repW ++ invW tw56) := by
    rw [evalWord_append, evalWord_append, evalWord_invW]
  rw [e]
  exact evalWord_eq_of_wordL (by decide +kernel)

theorem cls56 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC C18.x C18.y) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC C18.x C18.y) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨56, by norm_num⟩))) :=
  ⟨C18.covered, eval_mem _, C18.theta_conj.trans fix56⟩

theorem cls0 : (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC ([] : SW 2) []) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC ([] : SW 2) []) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord ⟨0, by norm_num⟩))) := by
  have e1 : xdataB'.eval (XData.wordC ([] : SW 2) []) = 1 := rfl
  refine ⟨fun v hv => ?_, eval_mem _, ?_⟩
  · rw [e1, one_mul]; exact C1.covered v hv
  · have h1 : (⟨xdataB'.eval (XData.wordC ([] : SW 2) []), eval_mem _⟩ : CFSG.Monster.B.KB) = 1 :=
      Subtype.ext e1
    have h2 : co2RepWord ⟨0, by norm_num⟩ = [] := by decide
    rw [h1, map_one, h2]
    exact isConj_iff.2 ⟨1, by simp [translate, evalWord]⟩

/-- For each Co2 class `i` with representative of 2-power order, the certificate holds: every `v` in
the carrier `E` satisfies that `[x_i, y_i] * v` is a commutator of `B`, and `θ [x_i, y_i]` is
conjugate to the class representative of `i`. -/
theorem cls (i : Fin 60) (hi : ∃ k : ℕ, co2RepOrder i = 2 ^ k) :
    (∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC (xs i.val) (ys i.val)) * v ∈
      commutatorSet NativeSporadic.B) ∧
    ∃ h : xdataB'.eval (XData.wordC (xs i.val) (ys i.val)) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (evalWord (translate (co2RepWord i))) := by
  rcases idx_cases i hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have e : i = ⟨0, by norm_num⟩ := Fin.ext h
    subst e
    exact cls0
  · have e : i = ⟨3, by norm_num⟩ := Fin.ext h
    subst e
    exact cls3
  · have e : i = ⟨4, by norm_num⟩ := Fin.ext h
    subst e
    exact cls4
  · have e : i = ⟨5, by norm_num⟩ := Fin.ext h
    subst e
    exact cls5
  · have e : i = ⟨6, by norm_num⟩ := Fin.ext h
    subst e
    exact cls6
  · have e : i = ⟨7, by norm_num⟩ := Fin.ext h
    subst e
    exact cls7
  · have e : i = ⟨8, by norm_num⟩ := Fin.ext h
    subst e
    exact cls8
  · have e : i = ⟨9, by norm_num⟩ := Fin.ext h
    subst e
    exact cls9
  · have e : i = ⟨10, by norm_num⟩ := Fin.ext h
    subst e
    exact cls10
  · have e : i = ⟨11, by norm_num⟩ := Fin.ext h
    subst e
    exact cls11
  · have e : i = ⟨12, by norm_num⟩ := Fin.ext h
    subst e
    exact cls12
  · have e : i = ⟨29, by norm_num⟩ := Fin.ext h
    subst e
    exact cls29
  · have e : i = ⟨31, by norm_num⟩ := Fin.ext h
    subst e
    exact cls31
  · have e : i = ⟨32, by norm_num⟩ := Fin.ext h
    subst e
    exact cls32
  · have e : i = ⟨39, by norm_num⟩ := Fin.ext h
    subst e
    exact cls39
  · have e : i = ⟨40, by norm_num⟩ := Fin.ext h
    subst e
    exact cls40
  · have e : i = ⟨46, by norm_num⟩ := Fin.ext h
    subst e
    exact cls46
  · have e : i = ⟨55, by norm_num⟩ := Fin.ext h
    subst e
    exact cls55
  · have e : i = ⟨56, by norm_num⟩ := Fin.ext h
    subst e
    exact cls56

/-- **B piece A.** Every 2-element of the Baby Monster is a commutator, given the bridge `hrep` from the Co2
representatives to words in the seeds (and the sorried Co2 export facts). -/
theorem B_two_elements_final
    (hrep : ∀ i : Fin 60, co2Rep i = evalWord (translate (co2RepWord i))) :
    ∀ g : Carrier .B, (∃ N : ℕ, g ^ (2 ^ N) = 1) → g ∈ commutatorSet (Carrier .B) := by
  refine B_two_elements ⟨co2Rep, co2RepOrder, co2_conj_cover, co2Rep_orderOf⟩
    (fun i => xs i.1.val) (fun i => ys i.1.val) ?_ ?_
  · intro i
    obtain ⟨_, h, hc⟩ := cls i.1 i.2
    refine ⟨h, ?_⟩
    show IsConj _ (co2Rep i.1)
    rw [hrep]
    exact hc
  · intro i v hv
    exact (cls i.1 i.2).1 v hv

end CFSG.LeanEval.Ore.Sporadic.B.Extra
