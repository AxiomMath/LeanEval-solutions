module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.RepsAux

set_option maxSynthPendingDepth 3

/-!
# L-P1: every class of `Cl(O)` has an invertible integral ideal prime to `p`

Algebra only (`O` an order in an imaginary quadratic field in which `p` does not divide the
conductor; here: `p ∤ t² - 4q` ⇒ `p ∤ [O_K : ℤ[π]]`). Standard: for a class `c` and the finitely many
primes `𝔭 | p` of `O`, choose a representative `𝔟` and `β ∈ 𝔟⁻¹` not in any `𝔭𝔟⁻¹` (CRT); then
`β𝔟` is integral and prime to `p`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- **Node L-P1.** -/
theorem exists_rep_coprime (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (c : ClassGroup (OrdinaryEnd hW)) :
    ∃ (𝔞 : Ideal (OrdinaryEnd hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p := by
  obtain ⟨Q⟩ := qord_ordinaryEnd (shortW x.1 x.2) hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩

end RamanujanPetersson
