module

public import Mathlib.GroupTheory.Commutator.Basic
public import CFSG.Sporadic.Schreier.TitsInv
public import CFSG.Sporadic.Schreier.TitsDAction
public import CFSG.RankThree.PartOne.KE.TitsFiveCentralizer
public import LeanEval.Ore.Lie.Tits.CertGlueNH
public import LeanEval.Ore.Lie.Tits.SylowFinal

/-!
# Ore for the Tits group: finite certificates

Statements of the finite (computational) facts about the permutation group `titsD ≤ Sym(1755)`
(`≅ ²F₄(2)′`) used by the case analysis in `Tits/Reduction.lean`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Tits

open CFSG.Sporadic.Schreier.Tits CFSG.RankThree.PartOne.KE

/-- every element of the Sylow 2-subgroup `S` (order 2048) is a commutator in `titsD`. -/
theorem cert_two : ∀ g ∈ (titsSylow : Subgroup titsD), g ∈ commutatorSet titsD :=
  cert_two_proof

/-- every element of `C(t)` is a commutator. -/
theorem cert_Ct : ∀ g : titsD, g ∈ Subgroup.centralizer ({titsTD} : Set titsD) →
    g ∈ commutatorSet titsD :=
  cert_Ct_proof

/-- every element of `C_H(five)` (`H` = stabilizer of the point `0`) is a commutator. -/
theorem cert_C5 : ∀ g : titsD, g ∈ Subgroup.centralizer ({fiveD} : Set titsD) →
    (g : Equiv.Perm (Fin 1755)) 0 = 0 → g ∈ commutatorSet titsD :=
  cert_C5_proof

/-- a Sylow 3-subgroup: commutators, fixed-point free on points, `9` fixed lines. -/
theorem cert_three : ∃ P : Subgroup titsD, Nat.card P = 27 ∧
    (∀ g ∈ P, g ∈ commutatorSet titsD) ∧
    (∀ g ∈ P, g ≠ 1 → (∀ i : Fin 1755, (g : Equiv.Perm (Fin 1755)) i ≠ i) ∧
      Nat.card {l : Fin 2925 // titsDLineAct g l = l} = 9) :=
  Sylow.cert_three_proof

/-- a Sylow 5-subgroup: its nontrivial elements have exactly `5` fixed points. -/
theorem cert_five : ∃ P : Subgroup titsD, Nat.card P = 25 ∧
    ∀ g ∈ P, g ≠ 1 → Nat.card {i : Fin 1755 // (g : Equiv.Perm (Fin 1755)) i = i} = 5 :=
  Sylow.cert_five_proof

/-- a Sylow 13-subgroup: commutators, fixed-point free on points and lines. -/
theorem cert_thirteen : ∃ P : Subgroup titsD, Nat.card P = 13 ∧
    (∀ g ∈ P, g ∈ commutatorSet titsD) ∧
    (∀ g ∈ P, g ≠ 1 → (∀ i : Fin 1755, (g : Equiv.Perm (Fin 1755)) i ≠ i) ∧
      ∀ l : Fin 2925, titsDLineAct g l ≠ l) :=
  Sylow.cert_thirteen_proof

end CFSG.LeanEval.Ore.Tits
