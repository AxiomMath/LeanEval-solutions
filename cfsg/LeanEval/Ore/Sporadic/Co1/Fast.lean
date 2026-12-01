module

public import Certificates.Kernel.Co1B.C17591
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabCo1PowBound
public import CFSG.Certificates.Kernel.Co1BSpinSound

/-!
# Fast kernel evaluation of the `boundOK` level checks (generic in the order `n`)

`levelV` is a kernel-friendly (bitset / packed-matrix) version of `lvlOK`; `lvlOK_of_levelV` proves
that it implies the specification used by `TabCo1.card_le_of_boundOK`.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2.Native
  CFSG.HardMathSupport.Dickson.I271.TabCo1 CertificateChecks.KernelCo1B

theorem array_all_toList {α : Type} (x : Array α) (p : α → Bool) : x.all p = x.toList.all p := by
  rw [Bool.eq_iff_iff, Array.all_eq_true, List.all_eq_true]
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simpa using h i (by simpa using hi)
  · intro h i hi
    exact h _ (by simp)

/-- Packed transposed power tables. -/
@[expose] noncomputable def tlOf (cs : Array (Array Nat)) : List Nat :=
  cs.toList.map fun A => packL A.toList

@[expose] noncomputable def vmP (nT : Nat) (TL : List Nat) (a x : Nat) : Nat :=
  if a < nT then vmF 24 (TL.getD a 0) x else 0

@[expose] noncomputable def fP (nT : Nat) (TL b : List Nat) (F : List (Nat × Nat)) : Nat :=
  F.foldl (fun acc s => acc ^^^ vmP nT TL s.2 (b.getD s.1 0)) 0

@[expose] noncomputable def combP (nT : Nat) (TL S : List Nat) (F x : Nat) : Nat :=
  S.foldl (fun acc a => acc ^^^ vmP nT TL a x) F

@[expose] noncomputable def storeP (nT : Nat) (TL b : List Nat) (u : Nat)
    (conds : List Cond) : List (List Nat) :=
  conds.map fun c => typK Bound17591.XB (combP nT TL c.1 (fP nT TL b c.2) u) :: fP nT TL b c.2 :: c.1

@[expose] noncomputable def condsP (nT : Nat) (TL : List Nat) (CF : List (List Nat)) (x : Nat) : Bool :=
  CF.all fun c => Nat.beq (typK Bound17591.XB (combP nT TL c.tail.tail (c.tail.headD 0) x)) (c.headD 0)

/-- The fast level check. -/
@[expose] noncomputable def levelV (nT : Nat) (TL base : List Nat) (conds : List (List Cond))
    (cnts : List Nat) (i : Nat) : Bool :=
  memK Bound17591.XB (base.getD i 0) &&
    Nat.ble (cntTabK (condsP nT TL (storeP nT TL (base.take i) (base.getD i 0) (conds.getD i [])))
      CertificateChecks.KernelCo1B.CV.F 0 117) (cnts.getD i 0)

theorem beq_nat' (a b : Nat) : (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact beq_false_of_ne (Nat.ne_of_beq_eq_false h)
  · exact beq_iff_eq.2 (Nat.eq_of_beq_eq_true h)

variable {cs : Array (Array Nat)} {TL : List Nat}

theorem vm_cs (hcs : cs = (TL.map (unpackR 24)).toArray) (a x : Nat) :
    vecMulN 24 (cs.getD a #[]) x = vmP TL.length TL a x := by
  subst hcs
  unfold vmP
  by_cases ha : a < TL.length
  · rw [if_pos ha]
    have hlt : a < (TL.map (unpackR 24)).toArray.size := by simpa using ha
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_toArray, List.getElem_map, CFSG.KC.F2W.vecMulN_unpackR,
      List.getD_eq_getElem _ _ ha]
  · rw [if_neg ha]
    have hge : ¬ a < (TL.map (unpackR 24)).toArray.size := by simpa using ha
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Bound17591.vecMulN_empty x

theorem fN_eq (hcs : cs = (TL.map (unpackR 24)).toArray) (b : List Nat) (F : List (Nat × Nat)) :
    fN cs b F = fP TL.length TL b F := by
  unfold fN fP slotN
  simp only [vm_cs hcs]

theorem combN_eq (hcs : cs = (TL.map (unpackR 24)).toArray) (S : List Nat) (F x : Nat) :
    combN cs S F x = combP TL.length TL S F x := by
  unfold combN combP
  simp only [vm_cs hcs]

theorem conds_all_eq (hcs : cs = (TL.map (unpackR 24)).toArray) (b : List Nat) (u x : Nat) :
    ∀ conds : List Cond,
    conds.all (fun c => typN (xsSet ()) (combN cs c.1 (fN cs b c.2) x) ==
      typN (xsSet ()) (combN cs c.1 (fN cs b c.2) u)) =
      condsP TL.length TL (storeP TL.length TL b u conds) x := by
  intro conds
  unfold condsP storeP
  rw [List.all_map]
  congr 1
  funext c
  simp only [Function.comp, List.tail_cons, List.headD_cons]
  rw [Bound17591.typN_eq, Bound17591.typN_eq, combN_eq hcs, combN_eq hcs, fN_eq hcs, beq_nat']

theorem lvlOK_of_levelV (hcs : cs = (TL.map (unpackR 24)).toArray) (base : List Nat)
    (conds : List (List Cond)) (cnts : List Nat) (i : Nat)
    (h : levelV TL.length TL base conds cnts i = true) :
    lvlOK (xsSet ()) cs base i (conds.getD i []) (cnts.getD i 0) = true := by
  unfold levelV at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hm, hc⟩ := h
  unfold lvlOK candList
  rw [Bound17591.mem_eq, hm, Bool.true_and]
  rw [Bound17591.foldl_filter (fun (c : Cond) x =>
    typN (xsSet ()) (combN cs c.1 (fN cs (base.take i) c.2) x) ==
    typN (xsSet ()) (combN cs c.1 (fN cs (base.take i) c.2) (base.getD i 0)))]
  simp only [conds_all_eq hcs]
  rw [Bound17591.filter_length]
  exact decide_eq_true (Nat.le_of_ble_eq_true hc)

end CFSG.LeanEval.Ore.Co1S
