module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySpBasic
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySpLargeAux

/-!
# Forms families: size, symplectic groups `Sp_{2n}(K)` (corpus model `StatedSp n K`)

`BLUEPRINT-MSForms.md` §4.  `B = matForm J id` with `J = [[0, 1], [-1, 0]]` on `Fin n ⊕ Fin n`;
the orbit group is the linear normaliser of `Sp`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable (n : ℕ) (K : Type) [Field K]

/-- `PSp_{2n}(K)`, `n ≥ 3`, is large: proper subgroups have index `> 2n` and `|S| > |K|^(4n)`. -/
theorem statedSp_largeSimple [Fintype K] (hn : 3 ≤ n)
    (hsimple : IsSimpleGroup (StatedProj (StatedSp n K))) : LargeSimple (StatedSp n K) := by
  haveI := hsimple
  have hq : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K)
    omega
  have hq0 : 0 < Nat.card K := by omega
  have hP : Nat.card K ^ (2 * (n * n) - 1) ≤ Nat.card (StatedProj (StatedSp n K)) := by
    have h := pow_le_card_psp (n := n) (K := K)
    have e : 2 * (n * n) = (2 * (n * n) - 1) + 1 := by
      have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    rw [e, pow_succ, mul_comm] at h
    rw [e] at h
    exact Nat.le_of_mul_le_mul_left h hq0
  have hcard : Fintype.card (Fin n ⊕ Fin n) = n + n := by simp
  refine ⟨hsimple, statedSp_not_comm (by omega), ?_, ?_⟩
  · intro H hH
    by_contra hle
    rw [not_lt] at hle
    have h1 := card_le_factorial_index H hH
    have h2 : H.index.factorial ≤ (2 * n).factorial :=
      Nat.factorial_le (by rw [hcard] at hle; omega)
    have h3 := two_mul_factorial_lt n hn
    have h4 : 2 ^ (2 * (n * n) - 1) ≤ Nat.card K ^ (2 * (n * n) - 1) :=
      Nat.pow_le_pow_left hq _
    omega
  · rw [hcard, ← Nat.card_eq_fintype_card]
    refine lt_of_lt_of_le ?_ hP
    calc Nat.card K ^ (2 * (n + n)) < Nat.card K ^ (2 * (n * n) - 1) :=
          Nat.pow_lt_pow_right hq (by have : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn; omega)
      _ ≤ _ := le_rfl

end NikolovSegal.MS.Forms
