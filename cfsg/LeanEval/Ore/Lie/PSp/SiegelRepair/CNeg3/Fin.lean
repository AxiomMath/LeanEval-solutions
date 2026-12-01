module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Finite check for `repair_C_neg_three` (q = 3, n = 3)
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

abbrev M3Z := Fin 3 → Fin 3 → ZMod 3

/-- entrywise matrix product -/
@[expose] def mmf (X Y : M3Z) : M3Z := fun i j => X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j

@[expose] def idf : M3Z := fun i j => if i = j then 1 else 0

/-- the block `ε • ((1 + B * C) * A)` -/
@[expose] def Ef (A B C : M3Z) (ε : ZMod 3) : M3Z :=
  fun i j => ε * mmf (fun r s => idf r s + mmf B C r s) A i j

@[expose] def detf (M : M3Z) : ZMod 3 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

@[expose] def HasMinorf (M : M3Z) : Prop :=
  ∃ a1 a2 b1 b2 : Fin 3, M a1 b1 * M a2 b2 - M a1 b2 * M a2 b1 ≠ 0

@[expose] def ZGood (A B C : M3Z) (ε : ZMod 3) : Prop :=
  (∀ i j, B i j = B j i) ∧ detf (Ef A B C ε) = 1 ∧ (∃ a b : Fin 3, a ≠ b ∧ Ef A B C ε a b ≠ 0) ∧
    HasMinorf (fun i j => Ef A B C ε i j - idf i j) ∧
    HasMinorf (fun i j => Ef A B C ε i j + idf i j)

instance (M : M3Z) : Decidable (HasMinorf M) := by unfold HasMinorf; infer_instance
instance (A B C : M3Z) (ε : ZMod 3) : Decidable (ZGood A B C ε) := by unfold ZGood; infer_instance

/-- the normal form `-1 + 2 E_ii` -/
@[expose] def Az (i : Fin 3) : M3Z := fun r c => if r = c then (if r = i then 1 else 2) else 0

/-- candidate moves -/
@[expose] def cands : Fin 3 → List M3Z
  | 0 => [![![1, 0, 1], ![0, 1, 0], ![1, 0, 1]], ![![2, 1, 2], ![1, 1, 1], ![2, 1, 2]], ![![0, 1, 0], ![1, 2, 1], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]]
  | 1 => [![![0, 1, 1], ![1, 1, 0], ![1, 0, 2]], ![![0, 2, 2], ![2, 1, 2], ![2, 2, 0]], ![![0, 1, 1], ![1, 0, 2], ![1, 2, 1]], ![![0, 0, 1], ![0, 0, 0], ![1, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]
  | 2 => [![![0, 1, 1], ![1, 0, 1], ![1, 1, 2]], ![![0, 2, 2], ![2, 1, 0], ![2, 0, 2]], ![![0, 1, 1], ![1, 1, 2], ![1, 2, 0]], ![![0, 0, 1], ![0, 1, 2], ![1, 2, 1]], ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]]

@[expose] def Csym (a b c d e f : ZMod 3) : M3Z := ![![a, b, c], ![b, d, e], ![c, e, f]]

theorem fin_check_0 : ∀ (a b c d e f : ZMod 3), (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) →
    ∃ B ∈ cands 0, ∃ ε : ZMod 3, (ε = 1 ∨ ε = 2) ∧ ZGood (Az 0) B (Csym a b c d e f) ε := by
  decide +kernel

theorem fin_check_1 : ∀ (a b c d e f : ZMod 3), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) →
    ∃ B ∈ cands 1, ∃ ε : ZMod 3, (ε = 1 ∨ ε = 2) ∧ ZGood (Az 1) B (Csym a b c d e f) ε := by
  decide +kernel

theorem fin_check_2 : ∀ (a b c d e f : ZMod 3), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) →
    ∃ B ∈ cands 2, ∃ ε : ZMod 3, (ε = 1 ∨ ε = 2) ∧ ZGood (Az 2) B (Csym a b c d e f) ε := by
  decide +kernel

theorem cond_0 : ∀ (a b c d e f : ZMod 3),
    (∃ r s : Fin 3, (r ≠ 0 ∨ s ≠ 0) ∧ Csym a b c d e f r s ≠ 0) → (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) := by
  decide

theorem cond_1 : ∀ (a b c d e f : ZMod 3),
    (∃ r s : Fin 3, (r ≠ 1 ∨ s ≠ 1) ∧ Csym a b c d e f r s ≠ 0) → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) := by
  decide

theorem cond_2 : ∀ (a b c d e f : ZMod 3),
    (∃ r s : Fin 3, (r ≠ 2 ∨ s ≠ 2) ∧ Csym a b c d e f r s ≠ 0) → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) := by
  decide

end CFSG.LeanEval.Ore
