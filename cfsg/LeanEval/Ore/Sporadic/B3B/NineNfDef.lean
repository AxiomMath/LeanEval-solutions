module

public import LeanEval.Ore.Sporadic.B3B.NineGood2

/-!
# 9-layer: normal-form records (definitions)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- matrix sum mod 3 -/
@[expose] def dgAdd (A B : Dg) : Dg := List.zipWith (fun r r' => List.zipWith (fun a b => (a + b) % 3) r r') A B

@[expose] def idD2 : Dg := [[2,0,0,0,0,0,0,0],[0,2,0,0,0,0,0,0],[0,0,2,0,0,0,0,0],[0,0,0,2,0,0,0,0],
  [0,0,0,0,2,0,0,0],[0,0,0,0,0,2,0,0],[0,0,0,0,0,0,2,0],[0,0,0,0,0,0,0,2]]

theorem WF_idD2 : WF idD2 := by decide +kernel
theorem toMat_idD2 : toMat idD2 = -1 := by decide +kernel

/-- all digit lists of length `n` over `{0,1,2}` -/
@[expose] def allDigits : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allDigits n).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]

theorem mem_allDigits : ∀ (l : List Nat), (∀ d ∈ l, d < 3) → l ∈ allDigits l.length := by
  intro l
  induction l with
  | nil => intro _; simp [allDigits]
  | cons a l ih =>
    intro h
    simp only [List.length_cons, allDigits, List.mem_flatMap]
    refine ⟨l, ih (fun d hd => h d (by simp [hd])), ?_⟩
    have : a < 3 := h a (by simp)
    interval_cases a <;> simp

theorem allDigits_prop : ∀ n, ∀ l ∈ allDigits n, l.length = n ∧ ∀ d ∈ l, d < 3 := by
  intro n
  induction n with
  | zero => intro l hl; simp [allDigits] at hl; subst hl; simp
  | succ n ih =>
    intro l hl
    simp only [allDigits, List.mem_flatMap] at hl
    obtain ⟨l', hl', hl2⟩ := hl
    have := ih l' hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl <;>
      refine ⟨by simp [this.1], ?_⟩ <;> intro d hd <;> simp at hd <;>
      rcases hd with rfl | hd <;> first | omega | exact this.2 d hd

/-- a normal-form record for one element `B` of `Q` -/
structure NFB where
  d : Nat
  PD : Dg
  FD : Dg
  L1 : Dg
  L2 : Dg
  ents : List (List Nat × Vl × Nat)
  reps : List (Vl × GCert)

@[expose] def nfOk (sD BD : Dg) (c : NFB) : Bool :=
  decide (WF c.L1) && decide (WF c.L2) && decide (WF c.PD) && decide (WF c.FD) && decide (c.d ≤ 8) &&
  (dgAdd (dgAdd (mulD c.L1 (packRows (dgAdd BD idD2))) (mulD c.L2 (packRows
      (dgAdd (dgAdd idD sD) (mulD sD (packRows sD)))))) (mulD c.PD (packRows c.FD)) == idD) &&
  ((c.FD.drop c.d).all fun row => row.all fun a => a == 0) &&
  (c.ents.map (·.1) == allDigits c.d) &&
  (c.ents.all fun e => decide (WFv e.2.1) && (mv BD e.2.1 == e.2.1) &&
    (match c.reps[e.2.2]? with
     | none => false
     | some rr => vsub (vadd (mv c.PD (e.1 ++ List.replicate (8 - c.d) 0)) e.2.1) (mv sD e.2.1) == rr.1)) &&
  (c.reps.all fun rr => decide (WFv rr.1) && goodC sD BD rr.1 rr.2)

end CFSG.LeanEval.Ore.B3B
