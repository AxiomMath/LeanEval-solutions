module

public import Mathlib.Data.List.Sort
public import LeanEval.Ore.Sporadic.HeC.SetsData
public import Certificates.Kernel.HeOrb.Final
public import CFSG.Sporadic.He.Action

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.Sporadic.He CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.KS.PEnum CFSG.KD.HeOrb CFSG.KC.HeOrb

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- insertion sort (structural, kernel-reducible) -/
@[expose] def ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: ins x l

@[expose] def isort : List ℕ → List ℕ
  | [] => []
  | x :: l => ins x (isort l)

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: l => by
    unfold ins
    split_ifs
    · exact List.Perm.refl _
    · exact ((ins_perm x l).cons y).trans (List.Perm.swap x y l)

theorem isort_perm : ∀ l : List ℕ, (isort l).Perm l
  | [] => List.Perm.refl _
  | x :: l => (ins_perm x (isort l)).trans ((isort_perm l).cons x)

/-- kernel checks of the data for the family of sets, split to keep kernel memory small -/
@[expose] def setsOK1 : Bool :=
  decide (Fsets.length = 2058) && decide (tA.length = 2058) && decide (tB.length = 2058) &&
  (tA.all fun t => decide (t < 2058)) && (tB.all fun t => decide (t < 2058)) &&
  (Fsets.all fun s => (s.all fun x => decide (x < 8330)) &&
      ((s.zip s.tail).all fun uv => decide (uv.1 < uv.2)))

@[expose] noncomputable def imgOK (f : ℕ → ℕ) (t : List ℕ) : Bool :=
  (List.range 2058).all (fun i =>
    isort ((Fsets.getD i []).map f) == Fsets.getD (t.getD i 0) [])

@[expose] noncomputable def setsOKA : Bool := imgOK (r32 AL) tA
@[expose] noncomputable def setsOKB : Bool := imgOK (r32 BE) tB
@[expose] def setsOKN : Bool := decide Fsets.Nodup

end CFSG.LeanEval.Ore.HeC
