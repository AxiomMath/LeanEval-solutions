module

public import LeanEval.Ore.Sporadic.B.P5A.HoddMain

/-!
# P5A: `hodd5A` for `B`, modulo the named inputs `HS2Cover`, `H_P5A_outer_wit`, `H_P5A_norm_wit`
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `H_P5A_outer_wit`: commutator witnesses in `B` for the outer representatives. -/
def H_P5A_outer_wit (reps : Fin 8 → NativeSporadic.B) : Prop :=
  ∀ (i : Fin 8) (a n : ℕ), sFiveA ∈ Subgroup.zpowers (sFiveA ^ a * reps i ^ n) →
    ¬ 3 ∣ orderOf (sFiveA ^ a * reps i ^ n) →
      sFiveA ^ a * reps i ^ n ∈ commutatorSet NativeSporadic.B

/-- `H_P5A_norm_wit`: an element of the 5A-normaliser acting on `sFiveA` by a power and
centralising `E` (the `5:4` factor of `N(⟨sFiveA⟩) = 5:4 × HS:2`). -/
def H_P5A_norm_wit : Prop :=
  ∃ (n : NativeSporadic.B) (m : ℕ), n * sFiveA * n⁻¹ = sFiveA ^ (m + 1) ∧ Nat.Coprime m 5 ∧
    ∀ k ∈ EFiveA, n * k = k * n

theorem hodd5A_of (reps : Fin 8 → NativeSporadic.B) (hcov : HS2Cover reps)
    (hwit : H_P5A_outer_wit reps) (hnorm : H_P5A_norm_wit) :
    ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B), sFiveA ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → g ∈ commutatorSet NativeSporadic.B := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  obtain ⟨n, m, h1, h2, h3⟩ := hnorm
  exact hodd_generic (G := NativeSporadic.B) sFiveA EFiveA reps
    (fun i k hk => P5A_inner n m h1 h2 h3 i k hk)
    (fun g hg => KFiveA_decomp hg) hcov.cover hwit

end CFSG.LeanEval.Ore.P5A
