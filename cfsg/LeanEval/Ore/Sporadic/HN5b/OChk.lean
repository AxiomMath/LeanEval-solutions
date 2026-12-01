module

public import LeanEval.Ore.Sporadic.HN5b.Defs
public import LeanEval.Ore.Sporadic.HN5b.OSound2
public import LeanEval.Ore.Sporadic.FixKit.Defs

/-! Definitions of the kernel checks for the orbit `Ω₂`; the data (`Om.mats`, `Om.KcF`, nets `Om.NA0`, `Om.NB0`,
`Om.NT0`) are plugged in by the files that state the checks. -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop

/-- `∀ i < cnt, f (lo + i)` -/
@[expose] noncomputable def allR (lo : Nat) (f : Nat → Bool) (cnt : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => and acc (f (Nat.add lo i))) cnt

theorem allR_true {lo cnt : Nat} {f : Nat → Bool} (h : allR lo f cnt = true) :
    ∀ i, i < cnt → f (lo + i) = true := by
  induction cnt with
  | zero => intro i hi; omega
  | succ cnt ih =>
    intro i hi
    have h' : and (allR lo f cnt) (f (Nat.add lo cnt)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact ih h'.1 i h1
    · exact h'.2

/-- matrix entry `(j, i)` of the `idx`-th matrix packed in the byte string `M` (`133 × 133` row-major) -/
@[expose] noncomputable def ent (M idx j i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight M (Nat.mul (nat_lit 8) (Nat.add (Nat.mul idx (nat_lit 17689))
    (Nat.add (Nat.mul j (nat_lit 133)) i)))) (nat_lit 256)

/-- coordinate `j` of the fixed vector `w` (stored after the two matrices) -/
@[expose] noncomputable def wEnt (M j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight M (Nat.mul (nat_lit 8) (Nat.add (nat_lit 35378) j))) (nat_lit 256)

end Om
