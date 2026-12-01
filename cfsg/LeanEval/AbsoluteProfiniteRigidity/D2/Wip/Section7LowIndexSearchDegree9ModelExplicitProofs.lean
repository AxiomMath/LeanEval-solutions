module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Recursion-safe explicit coverage certificates for the deep model-9 branches. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def p9 (pairs : List (Fin 9 × Fin 9)) : Equiv.Perm (Fin 9) :=
  (pairs.reverse.map fun p => Equiv.swap p.1 p.2).prod

def choices : List (Fin 9) := (List.finRange 9).tail
def rem6 : List (Fin 9) := choices.erase 6
def val6 : Equiv.Perm (Fin 9) := Equiv.swap 0 6 * 1
def tail6 : List (Fin 9) := rem6.tail
def fix6 := compatibleInvolutionsAux model9.x 8 tail6 val6
def pair6 (d : Fin 9) :=
  compatibleInvolutionsAux model9.x 8 (tail6.erase d)
    (Equiv.swap 1 d * val6)

def restFix6 : List (Fin 9) := tail6.tail
def fix6Child (d : Fin 9) :=
  compatibleInvolutionsAux model9.x 7 (restFix6.erase d)
    (Equiv.swap 2 d * val6)

private theorem fix6Fixed :
    compatibleInvolutionsAux model9.x 7 restFix6 val6 = [] := by decide
private theorem fix6Child3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 3)
      (Equiv.swap 2 3 * val6) = [] := by decide
private theorem fix6Child4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 4)
      (Equiv.swap 2 4 * val6) = [] := by decide
private theorem fix6Child5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 5)
      (Equiv.swap 2 5 * val6) = [] := by decide
private theorem fix6Child7 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 7)
      (Equiv.swap 2 7 * val6) = [] := by decide

def val6Pair8 : Equiv.Perm (Fin 9) :=
  Equiv.swap 2 8 * val6
def restFix6Pair8 : List (Fin 9) := restFix6.erase 8
def restFix6Pair8Tail : List (Fin 9) := restFix6Pair8.tail
def fix6Pair8Child (d : Fin 9) :=
  compatibleInvolutionsAux model9.x 6 (restFix6Pair8Tail.erase d)
    (Equiv.swap 3 d * val6Pair8)

private theorem fix6Pair8Fixed :
    compatibleInvolutionsAux model9.x 6 restFix6Pair8Tail val6Pair8 =
      [p9 [(0, 6), (2, 8)]] := by decide
private theorem fix6Pair8Child4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 4)
      (Equiv.swap 3 4 * val6Pair8) = [] := by decide
private theorem fix6Pair8Child5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 5)
      (Equiv.swap 3 5 * val6Pair8) = [] := by decide
private theorem fix6Pair8Child7 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 7)
      (Equiv.swap 3 7 * val6Pair8) = [] := by decide

private theorem fix6Child8 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 8)
      (Equiv.swap 2 8 * val6) = [p9 [(0, 6), (2, 8)]] := by
  change (if partialCubeCompatibleB model9.x val6Pair8 restFix6Pair8 = true
    then compatibleInvolutionsAux model9.x 6 restFix6Pair8Tail val6Pair8 ++
      restFix6Pair8Tail.flatMap (fun d =>
        compatibleInvolutionsAux model9.x 6 (restFix6Pair8Tail.erase d)
          (Equiv.swap 3 d * val6Pair8))
    else []) = _
  rw [show partialCubeCompatibleB model9.x val6Pair8
      restFix6Pair8 = true by decide]
  simp only [if_true]
  rw [fix6Pair8Fixed]
  rw [show restFix6Pair8Tail = [4, 5, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix6Pair8Child4, fix6Pair8Child5, fix6Pair8Child7]
  rfl

private theorem fix6Result :
    compatibleInvolutionsAux model9.x 8 tail6 val6 =
      [p9 [(0, 6), (2, 8)]] := by
  change (if partialCubeCompatibleB model9.x val6 tail6 = true
    then compatibleInvolutionsAux model9.x 7 restFix6 val6 ++
      restFix6.flatMap (fun d =>
        compatibleInvolutionsAux model9.x 7 (restFix6.erase d)
          (Equiv.swap 2 d * val6))
    else []) = _
  rw [show partialCubeCompatibleB model9.x val6 tail6 = true by decide]
  simp only [if_true]
  rw [fix6Fixed]
  rw [show restFix6 = [3, 4, 5, 7, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix6Child3, fix6Child4, fix6Child5, fix6Child7, fix6Child8]
  rfl

private theorem aux_step {n : ℕ} (x : Equiv.Perm (Fin n))
    (fuel : ℕ) (a : Fin n) (rest : List (Fin n))
    (b : Equiv.Perm (Fin n))
    (h : partialCubeCompatibleB x b (a :: rest) = true) :
    compatibleInvolutionsAux x (fuel + 1) (a :: rest) b =
      compatibleInvolutionsAux x fuel rest b ++
        rest.flatMap (fun c => compatibleInvolutionsAux x fuel
          (rest.erase c) (Equiv.swap a c * b)) := by
  rw [compatibleInvolutionsAux.eq_def, Nat.add_one]
  simp only
  rw [if_pos h]

private theorem aux_nil_of_partial_ne {n : ℕ}
    (x : Equiv.Perm (Fin n)) (fuel : ℕ) (remaining : List (Fin n))
    (b : Equiv.Perm (Fin n))
    (h : partialCubeCompatibleB x b remaining ≠ true) :
    compatibleInvolutionsAux x (fuel + 1) remaining b = [] := by
  rw [compatibleInvolutionsAux.eq_def, Nat.add_one]
  simp only
  rw [if_neg h]

private theorem partial_nil_false_of_steps {n : ℕ}
    (x b : Equiv.Perm (Fin n)) (i i₁ i₂ i₃ out : Fin n)
    (h₁ : x⁻¹ i = i₁) (h₂ : x⁻¹ (b i₁) = i₂)
    (h₃ : x⁻¹ (b i₂) = i₃) (h₄ : b i₃ = out)
    (hout : out ≠ i) :
    partialCubeCompatibleB x b [] = false := by
  rw [partialCubeCompatibleB, List.all_eq_false]
  refine ⟨i, by simp, ?_⟩
  simp only [List.not_mem_nil, decide_false, Bool.false_or,
    decide_eq_true_eq]
  rw [h₁, h₂, h₃, h₄]
  exact hout

def val6Pair7 : Equiv.Perm (Fin 9) :=
  Equiv.swap 1 7 * val6
def rem6Pair7 : List (Fin 9) := tail6.erase 7
def rem6Pair7Tail : List (Fin 9) := rem6Pair7.tail
def rem6Pair7FixedTail : List (Fin 9) := rem6Pair7Tail.tail

private theorem pair6SevenFixedFixed :
    compatibleInvolutionsAux model9.x 6 rem6Pair7FixedTail val6Pair7 =
      [p9 [(0, 6), (1, 7)]] := by decide
private theorem pair6SevenFixedPair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 4)
      (Equiv.swap 3 4 * val6Pair7) = [] := by decide
private theorem pair6SevenFixedPair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 5)
      (Equiv.swap 3 5 * val6Pair7) = [] := by decide
private theorem pair6SevenFixedPair8 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 8)
      (Equiv.swap 3 8 * val6Pair7) = [] := by decide
private theorem pair6SevenFixed :
    compatibleInvolutionsAux model9.x 7 rem6Pair7Tail val6Pair7 =
      [p9 [(0, 6), (1, 7)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: rem6Pair7FixedTail) val6Pair7 = _
  rw [aux_step model9.x 6 3 rem6Pair7FixedTail val6Pair7
    (by decide)]
  rw [pair6SevenFixedFixed]
  rw [show rem6Pair7FixedTail = [4, 5, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair6SevenFixedPair4, pair6SevenFixedPair5,
    pair6SevenFixedPair8]
  rfl

private theorem pair6SevenPair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 8].erase 3)
      (Equiv.swap 2 3 * val6Pair7) = [] := by decide
private theorem pair6SevenPair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 8].erase 4)
      (Equiv.swap 2 4 * val6Pair7) = [] := by decide
private theorem pair6SevenPair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 8].erase 5)
      (Equiv.swap 2 5 * val6Pair7) = [] := by decide
private theorem pair6SevenPair8 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 8].erase 8)
      (Equiv.swap 2 8 * val6Pair7) = [] := by decide

private theorem pair6Seven :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 7)
      (Equiv.swap 1 7 * val6) = [p9 [(0, 6), (1, 7)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: rem6Pair7Tail) val6Pair7 = _
  rw [aux_step model9.x 7 2 rem6Pair7Tail val6Pair7 (by decide)]
  rw [pair6SevenFixed]
  rw [show rem6Pair7Tail = [3, 4, 5, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair6SevenPair3, pair6SevenPair4, pair6SevenPair5,
    pair6SevenPair8]
  rfl

private theorem pair6Two :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 2)
      (Equiv.swap 1 2 * val6) = [] := by decide
private theorem pair6Three :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 3)
      (Equiv.swap 1 3 * val6) = [] := by decide
private theorem pair6Four :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 4)
      (Equiv.swap 1 4 * val6) = [] := by decide
private theorem pair6Five :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 5)
      (Equiv.swap 1 5 * val6) = [] := by decide
private theorem pair6Eight :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 7, 8].erase 8)
      (Equiv.swap 1 8 * val6) = [] := by decide

theorem modelPairedSixExplicitData :
    [p9 [(0, 6), (2, 8)], p9 [(0, 6), (1, 7)]] =
      compatibleInvolutionsAux model9.x 9 rem6 val6 := by
  symm
  change compatibleInvolutionsAux model9.x 9 (1 :: tail6) val6 = _
  rw [aux_step model9.x 8 1 tail6 val6 (by decide)]
  rw [fix6Result]
  rw [show tail6 = [2, 3, 4, 5, 7, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair6Two, pair6Three, pair6Four, pair6Five,
    pair6Seven, pair6Eight]
  rfl

def rem7 : List (Fin 9) := choices.erase 7
def val7 : Equiv.Perm (Fin 9) := Equiv.swap 0 7 * 1
def tail7 : List (Fin 9) := rem7.tail
def rest7 : List (Fin 9) := tail7.tail
def val7Pair6 : Equiv.Perm (Fin 9) := Equiv.swap 2 6 * val7
def rest7Pair6 : List (Fin 9) := rest7.erase 6
def rest7Pair6Tail : List (Fin 9) := rest7Pair6.tail

private theorem fix7Pair6Fixed :
    compatibleInvolutionsAux model9.x 6 rest7Pair6Tail val7Pair6 =
      [p9 [(0, 7), (2, 6)]] := by decide
private theorem fix7Pair6Pair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 4)
      (Equiv.swap 3 4 * val7Pair6) = [] := by decide
private theorem fix7Pair6Pair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 5)
      (Equiv.swap 3 5 * val7Pair6) = [] := by decide
private theorem fix7Pair6Pair8 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 8)
      (Equiv.swap 3 8 * val7Pair6) = [] := by decide
private theorem fix7Pair6 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 6)
      (Equiv.swap 2 6 * val7) = [p9 [(0, 7), (2, 6)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: rest7Pair6Tail) val7Pair6 = _
  rw [aux_step model9.x 6 3 rest7Pair6Tail val7Pair6 (by decide)]
  rw [fix7Pair6Fixed]
  rw [show rest7Pair6Tail = [4, 5, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix7Pair6Pair4, fix7Pair6Pair5, fix7Pair6Pair8]
  rfl

private theorem fix7Fixed :
    compatibleInvolutionsAux model9.x 7 rest7 val7 = [] := by decide
private theorem fix7Pair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 3)
      (Equiv.swap 2 3 * val7) = [] := by decide
private theorem fix7Pair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 4)
      (Equiv.swap 2 4 * val7) = [] := by decide
private theorem fix7Pair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 5)
      (Equiv.swap 2 5 * val7) = [] := by decide
private theorem fix7Pair8 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 8)
      (Equiv.swap 2 8 * val7) = [] := by decide
private theorem fix7Result :
    compatibleInvolutionsAux model9.x 8 tail7 val7 =
      [p9 [(0, 7), (2, 6)]] := by
  change compatibleInvolutionsAux model9.x 8 (2 :: rest7) val7 = _
  rw [aux_step model9.x 7 2 rest7 val7 (by decide)]
  rw [fix7Fixed]
  rw [show rest7 = [3, 4, 5, 6, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix7Pair3, fix7Pair4, fix7Pair5, fix7Pair6, fix7Pair8]
  rfl

def val7Pair8 : Equiv.Perm (Fin 9) := Equiv.swap 1 8 * val7
def rem7Pair8 : List (Fin 9) := tail7.erase 8
def rem7Pair8Tail : List (Fin 9) := rem7Pair8.tail
def rem7Pair8FixedTail : List (Fin 9) := rem7Pair8Tail.tail

private theorem pair7EightFixedFixed :
    compatibleInvolutionsAux model9.x 6 rem7Pair8FixedTail val7Pair8 =
      [p9 [(0, 7), (1, 8)]] := by decide
private theorem pair7EightFixedPair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 4)
      (Equiv.swap 3 4 * val7Pair8) = [] := by decide
private theorem pair7EightFixedPair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 5)
      (Equiv.swap 3 5 * val7Pair8) = [] := by decide
private theorem pair7EightFixedPair6 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 6)
      (Equiv.swap 3 6 * val7Pair8) = [] := by decide
private theorem pair7EightFixed :
    compatibleInvolutionsAux model9.x 7 rem7Pair8Tail val7Pair8 =
      [p9 [(0, 7), (1, 8)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: rem7Pair8FixedTail) val7Pair8 = _
  rw [aux_step model9.x 6 3 rem7Pair8FixedTail val7Pair8 (by decide)]
  rw [pair7EightFixedFixed]
  rw [show rem7Pair8FixedTail = [4, 5, 6] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair7EightFixedPair4, pair7EightFixedPair5,
    pair7EightFixedPair6]
  rfl

private theorem pair7EightPair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6].erase 3)
      (Equiv.swap 2 3 * val7Pair8) = [] := by decide
private theorem pair7EightPair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6].erase 4)
      (Equiv.swap 2 4 * val7Pair8) = [] := by decide
private theorem pair7EightPair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6].erase 5)
      (Equiv.swap 2 5 * val7Pair8) = [] := by decide
private theorem pair7EightPair6 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6].erase 6)
      (Equiv.swap 2 6 * val7Pair8) = [] := by decide
private theorem pair7Eight :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 8)
      (Equiv.swap 1 8 * val7) = [p9 [(0, 7), (1, 8)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: rem7Pair8Tail) val7Pair8 = _
  rw [aux_step model9.x 7 2 rem7Pair8Tail val7Pair8 (by decide)]
  rw [pair7EightFixed]
  rw [show rem7Pair8Tail = [3, 4, 5, 6] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair7EightPair3, pair7EightPair4, pair7EightPair5,
    pair7EightPair6]
  rfl

private theorem pair7Two :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 2)
      (Equiv.swap 1 2 * val7) = [] := by decide
private theorem pair7Three :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 3)
      (Equiv.swap 1 3 * val7) = [] := by decide
private theorem pair7Four :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 4)
      (Equiv.swap 1 4 * val7) = [] := by decide
private theorem pair7Five :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 5)
      (Equiv.swap 1 5 * val7) = [] := by decide
private theorem pair7Six :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 8].erase 6)
      (Equiv.swap 1 6 * val7) = [] := by decide

theorem modelPairedSevenExplicitData :
    [p9 [(0, 7), (2, 6)], p9 [(0, 7), (1, 8)]] =
      compatibleInvolutionsAux model9.x 9 rem7 val7 := by
  symm
  change compatibleInvolutionsAux model9.x 9 (1 :: tail7) val7 = _
  rw [aux_step model9.x 8 1 tail7 val7 (by decide)]
  rw [fix7Result]
  rw [show tail7 = [2, 3, 4, 5, 6, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair7Two, pair7Three, pair7Four, pair7Five, pair7Six,
    pair7Eight]
  rfl

def rem8 : List (Fin 9) := choices.erase 8
def val8 : Equiv.Perm (Fin 9) := Equiv.swap 0 8 * 1
def tail8 : List (Fin 9) := rem8.tail
def rest8 : List (Fin 9) := tail8.tail
def val8Pair7 : Equiv.Perm (Fin 9) := Equiv.swap 2 7 * val8
def rest8Pair7 : List (Fin 9) := rest8.erase 7
def rest8Pair7Tail : List (Fin 9) := rest8Pair7.tail

private theorem fix8Pair7Fixed :
    compatibleInvolutionsAux model9.x 6 rest8Pair7Tail val8Pair7 =
      [p9 [(0, 8), (2, 7)]] := by decide
private theorem fix8Pair7Pair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 4)
      (Equiv.swap 3 4 * val8Pair7) = [] := by decide
private theorem fix8Pair7Pair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 5)
      (Equiv.swap 3 5 * val8Pair7) = [] := by decide
private theorem fix8Pair7Pair6 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 6)
      (Equiv.swap 3 6 * val8Pair7) = [] := by decide
private theorem fix8Pair7 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 7)
      (Equiv.swap 2 7 * val8) = [p9 [(0, 8), (2, 7)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: rest8Pair7Tail) val8Pair7 = _
  rw [aux_step model9.x 6 3 rest8Pair7Tail val8Pair7 (by decide)]
  rw [fix8Pair7Fixed]
  rw [show rest8Pair7Tail = [4, 5, 6] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix8Pair7Pair4, fix8Pair7Pair5, fix8Pair7Pair6]
  rfl

private theorem fix8Fixed :
    compatibleInvolutionsAux model9.x 7 rest8 val8 = [] := by decide
private theorem fix8Pair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 3)
      (Equiv.swap 2 3 * val8) = [] := by decide
private theorem fix8Pair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 4)
      (Equiv.swap 2 4 * val8) = [] := by decide
private theorem fix8Pair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 5)
      (Equiv.swap 2 5 * val8) = [] := by decide
private theorem fix8Pair6 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 6)
      (Equiv.swap 2 6 * val8) = [] := by decide
private theorem fix8Result :
    compatibleInvolutionsAux model9.x 8 tail8 val8 =
      [p9 [(0, 8), (2, 7)]] := by
  change compatibleInvolutionsAux model9.x 8 (2 :: rest8) val8 = _
  rw [aux_step model9.x 7 2 rest8 val8 (by decide)]
  rw [fix8Fixed]
  rw [show rest8 = [3, 4, 5, 6, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [fix8Pair3, fix8Pair4, fix8Pair5, fix8Pair6, fix8Pair7]
  rfl

def val8Pair6 : Equiv.Perm (Fin 9) := Equiv.swap 1 6 * val8
def rem8Pair6 : List (Fin 9) := tail8.erase 6
def rem8Pair6Tail : List (Fin 9) := rem8Pair6.tail
def rem8Pair6FixedTail : List (Fin 9) := rem8Pair6Tail.tail

private theorem pair8SixFixedFixed :
    compatibleInvolutionsAux model9.x 6 rem8Pair6FixedTail val8Pair6 =
      [p9 [(0, 8), (1, 6)]] := by decide
private theorem pair8SixFixedPair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 4)
      (Equiv.swap 3 4 * val8Pair6) = [] := by decide
private theorem pair8SixFixedPair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 5)
      (Equiv.swap 3 5 * val8Pair6) = [] := by decide
private theorem pair8SixFixedPair7 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 7)
      (Equiv.swap 3 7 * val8Pair6) = [] := by decide
private theorem pair8SixFixed :
    compatibleInvolutionsAux model9.x 7 rem8Pair6Tail val8Pair6 =
      [p9 [(0, 8), (1, 6)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: rem8Pair6FixedTail) val8Pair6 = _
  rw [aux_step model9.x 6 3 rem8Pair6FixedTail val8Pair6 (by decide)]
  rw [pair8SixFixedFixed]
  rw [show rem8Pair6FixedTail = [4, 5, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair8SixFixedPair4, pair8SixFixedPair5,
    pair8SixFixedPair7]
  rfl

private theorem pair8SixPair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7].erase 3)
      (Equiv.swap 2 3 * val8Pair6) = [] := by decide
private theorem pair8SixPair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7].erase 4)
      (Equiv.swap 2 4 * val8Pair6) = [] := by decide
private theorem pair8SixPair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7].erase 5)
      (Equiv.swap 2 5 * val8Pair6) = [] := by decide
private theorem pair8SixPair7 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7].erase 7)
      (Equiv.swap 2 7 * val8Pair6) = [] := by decide
private theorem pair8Six :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 6)
      (Equiv.swap 1 6 * val8) = [p9 [(0, 8), (1, 6)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: rem8Pair6Tail) val8Pair6 = _
  rw [aux_step model9.x 7 2 rem8Pair6Tail val8Pair6 (by decide)]
  rw [pair8SixFixed]
  rw [show rem8Pair6Tail = [3, 4, 5, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair8SixPair3, pair8SixPair4, pair8SixPair5,
    pair8SixPair7]
  rfl

private theorem pair8Two :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 2)
      (Equiv.swap 1 2 * val8) = [] := by decide
private theorem pair8Three :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 3)
      (Equiv.swap 1 3 * val8) = [] := by decide
private theorem pair8Four :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 4)
      (Equiv.swap 1 4 * val8) = [] := by decide
private theorem pair8Five :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 5)
      (Equiv.swap 1 5 * val8) = [] := by decide
private theorem pair8Seven :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7].erase 7)
      (Equiv.swap 1 7 * val8) = [] := by decide

theorem modelPairedEightExplicitData :
    [p9 [(0, 8), (2, 7)], p9 [(0, 8), (1, 6)]] =
      compatibleInvolutionsAux model9.x 9 rem8 val8 := by
  symm
  change compatibleInvolutionsAux model9.x 9 (1 :: tail8) val8 = _
  rw [aux_step model9.x 8 1 tail8 val8 (by decide)]
  rw [fix8Result]
  rw [show tail8 = [2, 3, 4, 5, 6, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pair8Two, pair8Three, pair8Four, pair8Five, pair8Six,
    pair8Seven]
  rfl

def fixedAfterOne : List (Equiv.Perm (Fin 9)) :=
  compatibleInvolutionsAux model9.x 8 choices.tail 1

private theorem fixedAfterOneDrop :
    (compatibleInvolutionsAux model9.x 8 choices.tail 1).drop 8 =
    [p9 [(3, 8), (5, 7)], p9 [(3, 8), (4, 6)]] := by decide

def pairedAfterOne (d : Fin 9) : List (Equiv.Perm (Fin 9)) :=
  compatibleInvolutionsAux model9.x 8 (choices.tail.erase d)
    (Equiv.swap 1 d * 1)

private theorem pairedAfterOne2 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 2)
      (Equiv.swap 1 2 * 1) = [] := by decide
private theorem pairedAfterOne3 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 3)
      (Equiv.swap 1 3 * 1) = [p9 [(1, 3), (2, 4)]] := by decide
private theorem pairedAfterOne4 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 4)
      (Equiv.swap 1 4 * 1) = [p9 [(1, 4), (2, 5)]] := by decide
private theorem pairedAfterOne5 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 5)
      (Equiv.swap 1 5 * 1) = [p9 [(1, 5), (2, 3)]] := by decide
def afterOne6Val : Equiv.Perm (Fin 9) := Equiv.swap 1 6 * 1
def afterOne6Rest : List (Fin 9) := (choices.tail.erase 6).tail
def afterOne6Pair7Val : Equiv.Perm (Fin 9) :=
  Equiv.swap 2 7 * afterOne6Val
def afterOne6Pair7Rest : List (Fin 9) := afterOne6Rest.erase 7
def afterOne6Pair7Tail : List (Fin 9) := afterOne6Pair7Rest.tail
private theorem afterOne6Pair7Fixed :
    compatibleInvolutionsAux model9.x 6 afterOne6Pair7Tail
      afterOne6Pair7Val = [p9 [(1, 6), (2, 7)]] := by decide
private theorem modelXInvTwo : model9.x⁻¹ (2 : Fin 9) = 1 := by decide
def afterOne6Bad4 : Equiv.Perm (Fin 9) :=
  Equiv.swap 5 8 * (Equiv.swap 3 4 * afterOne6Pair7Val)
private theorem afterOne6Bad4Step2 :
    model9.x⁻¹ (afterOne6Bad4 1) = 8 := by decide
private theorem afterOne6Bad4Step3 :
    model9.x⁻¹ (afterOne6Bad4 8) = 4 := by decide
private theorem afterOne6Bad4Step4 : afterOne6Bad4 4 = 3 := by decide
private theorem afterOne6Bad4Partial :
    partialCubeCompatibleB model9.x afterOne6Bad4 [] = false :=
  partial_nil_false_of_steps model9.x afterOne6Bad4 2 1 8 4 3
    modelXInvTwo afterOne6Bad4Step2 afterOne6Bad4Step3
    afterOne6Bad4Step4 (by decide)
private theorem afterOne6Bad4Aux :
    compatibleInvolutionsAux model9.x 5 ([8].erase 8)
      (Equiv.swap 5 8 * (Equiv.swap 3 4 * afterOne6Pair7Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne6Bad4 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne6Bad4
  rw [afterOne6Bad4Partial]
  decide
def afterOne6Bad5 : Equiv.Perm (Fin 9) :=
  Equiv.swap 4 8 * (Equiv.swap 3 5 * afterOne6Pair7Val)
private theorem afterOne6Bad5Step2 :
    model9.x⁻¹ (afterOne6Bad5 1) = 8 := by decide
private theorem afterOne6Bad5Step3 :
    model9.x⁻¹ (afterOne6Bad5 8) = 3 := by decide
private theorem afterOne6Bad5Step4 : afterOne6Bad5 3 = 5 := by decide
private theorem afterOne6Bad5Partial :
    partialCubeCompatibleB model9.x afterOne6Bad5 [] = false :=
  partial_nil_false_of_steps model9.x afterOne6Bad5 2 1 8 3 5
    modelXInvTwo afterOne6Bad5Step2 afterOne6Bad5Step3
    afterOne6Bad5Step4 (by decide)
private theorem afterOne6Bad5Aux :
    compatibleInvolutionsAux model9.x 5 ([8].erase 8)
      (Equiv.swap 4 8 * (Equiv.swap 3 5 * afterOne6Pair7Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne6Bad5 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne6Bad5
  rw [afterOne6Bad5Partial]
  decide
private theorem afterOne6Pair7Pair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 4)
      (Equiv.swap 3 4 * afterOne6Pair7Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (5 :: [8])
      (Equiv.swap 3 4 * afterOne6Pair7Val) = []
  rw [aux_step model9.x 5 5 [8]
    (Equiv.swap 3 4 * afterOne6Pair7Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [8]
      (Equiv.swap 3 4 * afterOne6Pair7Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne6Bad4Aux]
  rfl
private theorem afterOne6Pair7Pair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 5)
      (Equiv.swap 3 5 * afterOne6Pair7Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (4 :: [8])
      (Equiv.swap 3 5 * afterOne6Pair7Val) = []
  rw [aux_step model9.x 5 4 [8]
    (Equiv.swap 3 5 * afterOne6Pair7Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [8]
      (Equiv.swap 3 5 * afterOne6Pair7Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne6Bad5Aux]
  rfl
private theorem afterOne6Pair7Pair8 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 8].erase 8)
      (Equiv.swap 3 8 * afterOne6Pair7Val) = [] := by decide
private theorem afterOne6Pair7 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 7)
      (Equiv.swap 2 7 * afterOne6Val) = [p9 [(1, 6), (2, 7)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: afterOne6Pair7Tail) afterOne6Pair7Val = _
  rw [aux_step model9.x 6 3 afterOne6Pair7Tail
    afterOne6Pair7Val (by decide)]
  rw [afterOne6Pair7Fixed]
  rw [show afterOne6Pair7Tail = [4, 5, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne6Pair7Pair4, afterOne6Pair7Pair5,
    afterOne6Pair7Pair8]
  rfl
private theorem afterOne6Fixed :
    compatibleInvolutionsAux model9.x 7 afterOne6Rest afterOne6Val = [] := by decide
private theorem afterOne6Pair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 3)
      (Equiv.swap 2 3 * afterOne6Val) = [] := by decide
private theorem afterOne6Pair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 4)
      (Equiv.swap 2 4 * afterOne6Val) = [] := by decide
private theorem afterOne6Pair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 5)
      (Equiv.swap 2 5 * afterOne6Val) = [] := by decide
private theorem afterOne6Pair8 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 7, 8].erase 8)
      (Equiv.swap 2 8 * afterOne6Val) = [] := by decide
private theorem pairedAfterOne6 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 6)
      (Equiv.swap 1 6 * 1) = [p9 [(1, 6), (2, 7)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: afterOne6Rest) afterOne6Val = _
  rw [aux_step model9.x 7 2 afterOne6Rest afterOne6Val (by decide)]
  rw [afterOne6Fixed]
  rw [show afterOne6Rest = [3, 4, 5, 7, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne6Pair3, afterOne6Pair4, afterOne6Pair5,
    afterOne6Pair7, afterOne6Pair8]
  rfl

def afterOne7Val : Equiv.Perm (Fin 9) := Equiv.swap 1 7 * 1
def afterOne7Rest : List (Fin 9) := (choices.tail.erase 7).tail
def afterOne7Pair8Val : Equiv.Perm (Fin 9) :=
  Equiv.swap 2 8 * afterOne7Val
def afterOne7Pair8Rest : List (Fin 9) := afterOne7Rest.erase 8
def afterOne7Pair8Tail : List (Fin 9) := afterOne7Pair8Rest.tail
private theorem afterOne7Pair8Fixed :
    compatibleInvolutionsAux model9.x 6 afterOne7Pair8Tail
      afterOne7Pair8Val = [p9 [(1, 7), (2, 8)]] := by decide
def afterOne7Bad4 : Equiv.Perm (Fin 9) :=
  Equiv.swap 5 6 * (Equiv.swap 3 4 * afterOne7Pair8Val)
private theorem afterOne7Bad4Step2 :
    model9.x⁻¹ (afterOne7Bad4 1) = 6 := by decide
private theorem afterOne7Bad4Step3 :
    model9.x⁻¹ (afterOne7Bad4 6) = 4 := by decide
private theorem afterOne7Bad4Step4 : afterOne7Bad4 4 = 3 := by decide
private theorem afterOne7Bad4Partial :
    partialCubeCompatibleB model9.x afterOne7Bad4 [] = false :=
  partial_nil_false_of_steps model9.x afterOne7Bad4 2 1 6 4 3
    modelXInvTwo afterOne7Bad4Step2 afterOne7Bad4Step3
    afterOne7Bad4Step4 (by decide)
private theorem afterOne7Bad4Aux :
    compatibleInvolutionsAux model9.x 5 ([6].erase 6)
      (Equiv.swap 5 6 * (Equiv.swap 3 4 * afterOne7Pair8Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne7Bad4 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne7Bad4
  rw [afterOne7Bad4Partial]
  decide
def afterOne7Bad5 : Equiv.Perm (Fin 9) :=
  Equiv.swap 4 6 * (Equiv.swap 3 5 * afterOne7Pair8Val)
private theorem afterOne7Bad5Step2 :
    model9.x⁻¹ (afterOne7Bad5 1) = 6 := by decide
private theorem afterOne7Bad5Step3 :
    model9.x⁻¹ (afterOne7Bad5 6) = 3 := by decide
private theorem afterOne7Bad5Step4 : afterOne7Bad5 3 = 5 := by decide
private theorem afterOne7Bad5Partial :
    partialCubeCompatibleB model9.x afterOne7Bad5 [] = false :=
  partial_nil_false_of_steps model9.x afterOne7Bad5 2 1 6 3 5
    modelXInvTwo afterOne7Bad5Step2 afterOne7Bad5Step3
    afterOne7Bad5Step4 (by decide)
private theorem afterOne7Bad5Aux :
    compatibleInvolutionsAux model9.x 5 ([6].erase 6)
      (Equiv.swap 4 6 * (Equiv.swap 3 5 * afterOne7Pair8Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne7Bad5 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne7Bad5
  rw [afterOne7Bad5Partial]
  decide
private theorem afterOne7Pair8Pair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 4)
      (Equiv.swap 3 4 * afterOne7Pair8Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (5 :: [6])
      (Equiv.swap 3 4 * afterOne7Pair8Val) = []
  rw [aux_step model9.x 5 5 [6]
    (Equiv.swap 3 4 * afterOne7Pair8Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [6]
      (Equiv.swap 3 4 * afterOne7Pair8Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne7Bad4Aux]
  rfl
private theorem afterOne7Pair8Pair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 5)
      (Equiv.swap 3 5 * afterOne7Pair8Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (4 :: [6])
      (Equiv.swap 3 5 * afterOne7Pair8Val) = []
  rw [aux_step model9.x 5 4 [6]
    (Equiv.swap 3 5 * afterOne7Pair8Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [6]
      (Equiv.swap 3 5 * afterOne7Pair8Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne7Bad5Aux]
  rfl
private theorem afterOne7Pair8Pair6 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 6].erase 6)
      (Equiv.swap 3 6 * afterOne7Pair8Val) = [] := by decide
private theorem afterOne7Pair8 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 8)
      (Equiv.swap 2 8 * afterOne7Val) = [p9 [(1, 7), (2, 8)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: afterOne7Pair8Tail) afterOne7Pair8Val = _
  rw [aux_step model9.x 6 3 afterOne7Pair8Tail
    afterOne7Pair8Val (by decide)]
  rw [afterOne7Pair8Fixed]
  rw [show afterOne7Pair8Tail = [4, 5, 6] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne7Pair8Pair4, afterOne7Pair8Pair5,
    afterOne7Pair8Pair6]
  rfl
private theorem afterOne7Fixed :
    compatibleInvolutionsAux model9.x 7 afterOne7Rest afterOne7Val = [] := by decide
private theorem afterOne7Pair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 3)
      (Equiv.swap 2 3 * afterOne7Val) = [] := by decide
private theorem afterOne7Pair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 4)
      (Equiv.swap 2 4 * afterOne7Val) = [] := by decide
private theorem afterOne7Pair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 5)
      (Equiv.swap 2 5 * afterOne7Val) = [] := by decide
private theorem afterOne7Pair6 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 8].erase 6)
      (Equiv.swap 2 6 * afterOne7Val) = [] := by decide
private theorem pairedAfterOne7 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 7)
      (Equiv.swap 1 7 * 1) = [p9 [(1, 7), (2, 8)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: afterOne7Rest) afterOne7Val = _
  rw [aux_step model9.x 7 2 afterOne7Rest afterOne7Val (by decide)]
  rw [afterOne7Fixed]
  rw [show afterOne7Rest = [3, 4, 5, 6, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne7Pair3, afterOne7Pair4, afterOne7Pair5,
    afterOne7Pair6, afterOne7Pair8]
  rfl

def afterOne8Val : Equiv.Perm (Fin 9) := Equiv.swap 1 8 * 1
def afterOne8Rest : List (Fin 9) := (choices.tail.erase 8).tail
def afterOne8Pair6Val : Equiv.Perm (Fin 9) :=
  Equiv.swap 2 6 * afterOne8Val
def afterOne8Pair6Rest : List (Fin 9) := afterOne8Rest.erase 6
def afterOne8Pair6Tail : List (Fin 9) := afterOne8Pair6Rest.tail
private theorem afterOne8Pair6Fixed :
    compatibleInvolutionsAux model9.x 6 afterOne8Pair6Tail
      afterOne8Pair6Val = [p9 [(1, 8), (2, 6)]] := by decide
def afterOne8Bad4 : Equiv.Perm (Fin 9) :=
  Equiv.swap 5 7 * (Equiv.swap 3 4 * afterOne8Pair6Val)
private theorem afterOne8Bad4Step2 :
    model9.x⁻¹ (afterOne8Bad4 1) = 7 := by decide
private theorem afterOne8Bad4Step3 :
    model9.x⁻¹ (afterOne8Bad4 7) = 4 := by decide
private theorem afterOne8Bad4Step4 : afterOne8Bad4 4 = 3 := by decide
private theorem afterOne8Bad4Partial :
    partialCubeCompatibleB model9.x afterOne8Bad4 [] = false :=
  partial_nil_false_of_steps model9.x afterOne8Bad4 2 1 7 4 3
    modelXInvTwo afterOne8Bad4Step2 afterOne8Bad4Step3
    afterOne8Bad4Step4 (by decide)
private theorem afterOne8Bad4Aux :
    compatibleInvolutionsAux model9.x 5 ([7].erase 7)
      (Equiv.swap 5 7 * (Equiv.swap 3 4 * afterOne8Pair6Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne8Bad4 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne8Bad4
  rw [afterOne8Bad4Partial]
  decide
def afterOne8Bad5 : Equiv.Perm (Fin 9) :=
  Equiv.swap 4 7 * (Equiv.swap 3 5 * afterOne8Pair6Val)
private theorem afterOne8Bad5Step2 :
    model9.x⁻¹ (afterOne8Bad5 1) = 7 := by decide
private theorem afterOne8Bad5Step3 :
    model9.x⁻¹ (afterOne8Bad5 7) = 3 := by decide
private theorem afterOne8Bad5Step4 : afterOne8Bad5 3 = 5 := by decide
private theorem afterOne8Bad5Partial :
    partialCubeCompatibleB model9.x afterOne8Bad5 [] = false :=
  partial_nil_false_of_steps model9.x afterOne8Bad5 2 1 7 3 5
    modelXInvTwo afterOne8Bad5Step2 afterOne8Bad5Step3
    afterOne8Bad5Step4 (by decide)
private theorem afterOne8Bad5Aux :
    compatibleInvolutionsAux model9.x 5 ([7].erase 7)
      (Equiv.swap 4 7 * (Equiv.swap 3 5 * afterOne8Pair6Val)) = [] := by
  change compatibleInvolutionsAux model9.x 5 [] afterOne8Bad5 = []
  apply aux_nil_of_partial_ne model9.x 4 [] afterOne8Bad5
  rw [afterOne8Bad5Partial]
  decide
private theorem afterOne8Pair6Pair4 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 4)
      (Equiv.swap 3 4 * afterOne8Pair6Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (5 :: [7])
      (Equiv.swap 3 4 * afterOne8Pair6Val) = []
  rw [aux_step model9.x 5 5 [7]
    (Equiv.swap 3 4 * afterOne8Pair6Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [7]
      (Equiv.swap 3 4 * afterOne8Pair6Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne8Bad4Aux]
  rfl
private theorem afterOne8Pair6Pair5 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 5)
      (Equiv.swap 3 5 * afterOne8Pair6Val) = [] := by
  change compatibleInvolutionsAux model9.x 6 (4 :: [7])
      (Equiv.swap 3 5 * afterOne8Pair6Val) = []
  rw [aux_step model9.x 5 4 [7]
    (Equiv.swap 3 5 * afterOne8Pair6Val) (by decide)]
  rw [show compatibleInvolutionsAux model9.x 5 [7]
      (Equiv.swap 3 5 * afterOne8Pair6Val) = [] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne8Bad5Aux]
  rfl
private theorem afterOne8Pair6Pair7 :
    compatibleInvolutionsAux model9.x 6 ([4, 5, 7].erase 7)
      (Equiv.swap 3 7 * afterOne8Pair6Val) = [] := by decide
private theorem afterOne8Pair6 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 6)
      (Equiv.swap 2 6 * afterOne8Val) = [p9 [(1, 8), (2, 6)]] := by
  change compatibleInvolutionsAux model9.x 7
      (3 :: afterOne8Pair6Tail) afterOne8Pair6Val = _
  rw [aux_step model9.x 6 3 afterOne8Pair6Tail
    afterOne8Pair6Val (by decide)]
  rw [afterOne8Pair6Fixed]
  rw [show afterOne8Pair6Tail = [4, 5, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne8Pair6Pair4, afterOne8Pair6Pair5,
    afterOne8Pair6Pair7]
  rfl
private theorem afterOne8Fixed :
    compatibleInvolutionsAux model9.x 7 afterOne8Rest afterOne8Val = [] := by decide
private theorem afterOne8Pair3 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 3)
      (Equiv.swap 2 3 * afterOne8Val) = [] := by decide
private theorem afterOne8Pair4 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 4)
      (Equiv.swap 2 4 * afterOne8Val) = [] := by decide
private theorem afterOne8Pair5 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 5)
      (Equiv.swap 2 5 * afterOne8Val) = [] := by decide
private theorem afterOne8Pair7 :
    compatibleInvolutionsAux model9.x 7 ([3, 4, 5, 6, 7].erase 7)
      (Equiv.swap 2 7 * afterOne8Val) = [] := by decide
private theorem pairedAfterOne8 :
    compatibleInvolutionsAux model9.x 8 ([2, 3, 4, 5, 6, 7, 8].erase 8)
      (Equiv.swap 1 8 * 1) = [p9 [(1, 8), (2, 6)]] := by
  change compatibleInvolutionsAux model9.x 8
      (2 :: afterOne8Rest) afterOne8Val = _
  rw [aux_step model9.x 7 2 afterOne8Rest afterOne8Val (by decide)]
  rw [afterOne8Fixed]
  rw [show afterOne8Rest = [3, 4, 5, 6, 7] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [afterOne8Pair3, afterOne8Pair4, afterOne8Pair5,
    afterOne8Pair6, afterOne8Pair7]
  rfl

theorem modelFixedDropExplicitData :
    (compatibleInvolutionsAux model9.x 9 choices 1).drop 8 =
      [p9 [(3, 8), (5, 7)],
       p9 [(3, 8), (4, 6)],
       p9 [(1, 3), (2, 4)],
       p9 [(1, 4), (2, 5)],
       p9 [(1, 5), (2, 3)],
       p9 [(1, 6), (2, 7)],
       p9 [(1, 7), (2, 8)],
       p9 [(1, 8), (2, 6)]] := by
  change (compatibleInvolutionsAux model9.x 9 (1 :: choices.tail) 1).drop 8 = _
  rw [aux_step model9.x 8 1 choices.tail 1 (by decide)]
  have hle : 8 ≤
      (compatibleInvolutionsAux model9.x 8 choices.tail 1).length := by
    have hlength :
        ((compatibleInvolutionsAux model9.x 8 choices.tail 1).drop 8).length =
          (compatibleInvolutionsAux model9.x 8 choices.tail 1).length - 8 :=
      List.length_drop
    rw [fixedAfterOneDrop] at hlength
    simp only [List.length_cons, List.length_nil] at hlength
    omega
  rw [List.drop_append_of_le_length hle, fixedAfterOneDrop]
  rw [show choices.tail = [2, 3, 4, 5, 6, 7, 8] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [pairedAfterOne2, pairedAfterOne3, pairedAfterOne4,
    pairedAfterOne5, pairedAfterOne6, pairedAfterOne7, pairedAfterOne8]
  rfl

end

end Submission.Section7LowIndexSearch
