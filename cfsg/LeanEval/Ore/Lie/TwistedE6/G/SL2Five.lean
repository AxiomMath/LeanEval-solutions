module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Group

/-!
# ²E₆(5), route P, piece (ii): the `SL₂(F₅)` matrix lemma for the Levi factorisation

Every non-central `A ∈ SL₂(F₅)` is `B · (N B⁻¹ N⁻¹)` with `B ∈ SL₂(F₅)` unipotent (`B ≠ 1`,
`B⁵ = 1`) and `N ∈ GL₂(F₅)` (`N = diag(d,1)·m`, `d = det N`, `m ∈ SL₂`).  `N` cannot be taken in
`SL₂` in general.  Certificate: a table of 118 witnesses, checked by `decide`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core.SL2Five

/-- a witness row: `A` (4 entries), `B` (4 entries), `N` (4 entries), row-major -/
structure Row where
  a1 : ZMod 5
  a2 : ZMod 5
  a3 : ZMod 5
  a4 : ZMod 5
  b1 : ZMod 5
  b2 : ZMod 5
  b3 : ZMod 5
  b4 : ZMod 5
  n1 : ZMod 5
  n2 : ZMod 5
  n3 : ZMod 5
  n4 : ZMod 5
  deriving DecidableEq

/-- `A N B = B N`, `det B = 1`, `det N ≠ 0`, `B` unipotent and `≠ 1` -/
@[expose] def Row.ok (r : Row) : Bool :=
  decide (r.b1 * r.b4 - r.b2 * r.b3 = 1 ∧ r.n1 * r.n4 - r.n2 * r.n3 ≠ 0 ∧
    r.b1 + r.b4 = 2 ∧ (r.b1 ≠ 1 ∨ r.b2 ≠ 0 ∨ r.b3 ≠ 0) ∧
    (r.a1 * r.n1 + r.a2 * r.n3) * r.b1 + (r.a1 * r.n2 + r.a2 * r.n4) * r.b3 =
      r.b1 * r.n1 + r.b2 * r.n3 ∧
    (r.a1 * r.n1 + r.a2 * r.n3) * r.b2 + (r.a1 * r.n2 + r.a2 * r.n4) * r.b4 =
      r.b1 * r.n2 + r.b2 * r.n4 ∧
    (r.a3 * r.n1 + r.a4 * r.n3) * r.b1 + (r.a3 * r.n2 + r.a4 * r.n4) * r.b3 =
      r.b3 * r.n1 + r.b4 * r.n3 ∧
    (r.a3 * r.n1 + r.a4 * r.n3) * r.b2 + (r.a3 * r.n2 + r.a4 * r.n4) * r.b4 =
      r.b3 * r.n2 + r.b4 * r.n4)

@[expose] def tbl : List Row := [
  ⟨0, 1, 4, 0, 0, 1, 4, 2, 0, 1, 3, 2⟩,
  ⟨0, 1, 4, 1, 0, 1, 4, 2, 0, 1, 1, 4⟩,
  ⟨0, 1, 4, 2, 2, 4, 1, 0, 0, 1, 2, 4⟩,
  ⟨0, 1, 4, 3, 0, 1, 4, 2, 0, 1, 4, 1⟩,
  ⟨0, 1, 4, 4, 0, 1, 4, 2, 0, 1, 2, 3⟩,
  ⟨0, 2, 2, 0, 0, 2, 2, 2, 0, 1, 2, 1⟩,
  ⟨0, 2, 2, 1, 0, 2, 2, 2, 0, 1, 4, 2⟩,
  ⟨0, 2, 2, 2, 2, 3, 3, 0, 0, 1, 3, 2⟩,
  ⟨0, 2, 2, 3, 0, 2, 2, 2, 0, 1, 1, 3⟩,
  ⟨0, 2, 2, 4, 0, 2, 2, 2, 0, 1, 3, 4⟩,
  ⟨0, 3, 3, 0, 0, 3, 3, 2, 0, 1, 2, 4⟩,
  ⟨0, 3, 3, 1, 0, 3, 3, 2, 0, 1, 4, 3⟩,
  ⟨0, 3, 3, 2, 2, 2, 2, 0, 0, 1, 3, 3⟩,
  ⟨0, 3, 3, 3, 0, 3, 3, 2, 0, 1, 1, 2⟩,
  ⟨0, 3, 3, 4, 0, 3, 3, 2, 0, 1, 3, 1⟩,
  ⟨0, 4, 1, 0, 0, 4, 1, 2, 0, 1, 3, 3⟩,
  ⟨0, 4, 1, 1, 0, 4, 1, 2, 0, 1, 1, 1⟩,
  ⟨0, 4, 1, 2, 2, 1, 4, 0, 0, 1, 2, 1⟩,
  ⟨0, 4, 1, 3, 0, 4, 1, 2, 0, 1, 4, 4⟩,
  ⟨0, 4, 1, 4, 0, 4, 1, 2, 0, 1, 2, 2⟩,
  ⟨1, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 3⟩,
  ⟨1, 0, 2, 1, 1, 0, 1, 1, 1, 0, 0, 4⟩,
  ⟨1, 0, 3, 1, 1, 0, 1, 1, 1, 0, 0, 3⟩,
  ⟨1, 0, 4, 1, 1, 0, 1, 1, 1, 0, 0, 2⟩,
  ⟨1, 1, 0, 1, 1, 2, 0, 1, 1, 0, 0, 2⟩,
  ⟨1, 1, 1, 2, 0, 1, 4, 2, 1, 4, 0, 1⟩,
  ⟨1, 1, 2, 3, 1, 0, 2, 1, 0, 1, 3, 0⟩,
  ⟨1, 1, 3, 4, 1, 0, 3, 1, 0, 1, 2, 0⟩,
  ⟨1, 1, 4, 0, 0, 2, 2, 2, 0, 1, 4, 3⟩,
  ⟨1, 2, 0, 1, 1, 1, 0, 1, 1, 0, 0, 4⟩,
  ⟨1, 2, 1, 3, 1, 0, 1, 1, 0, 1, 2, 0⟩,
  ⟨1, 2, 2, 0, 0, 1, 4, 2, 0, 1, 4, 0⟩,
  ⟨1, 2, 3, 2, 0, 2, 2, 2, 1, 3, 0, 1⟩,
  ⟨1, 2, 4, 4, 1, 0, 4, 1, 0, 1, 3, 0⟩,
  ⟨1, 3, 0, 1, 1, 1, 0, 1, 1, 0, 0, 2⟩,
  ⟨1, 3, 1, 4, 1, 0, 1, 1, 0, 1, 3, 0⟩,
  ⟨1, 3, 2, 2, 0, 2, 2, 2, 0, 1, 4, 1⟩,
  ⟨1, 3, 3, 0, 0, 1, 4, 2, 0, 1, 1, 1⟩,
  ⟨1, 3, 4, 3, 1, 0, 4, 1, 0, 1, 2, 0⟩,
  ⟨1, 4, 0, 1, 1, 1, 0, 1, 1, 0, 0, 3⟩,
  ⟨1, 4, 1, 0, 0, 2, 2, 2, 0, 1, 1, 0⟩,
  ⟨1, 4, 2, 4, 1, 0, 2, 1, 0, 1, 2, 0⟩,
  ⟨1, 4, 3, 3, 1, 0, 3, 1, 0, 1, 3, 0⟩,
  ⟨1, 4, 4, 2, 0, 1, 4, 2, 0, 1, 1, 2⟩,
  ⟨2, 0, 0, 3, 3, 1, 1, 4, 0, 1, 2, 0⟩,
  ⟨2, 0, 1, 3, 0, 2, 2, 2, 0, 1, 2, 2⟩,
  ⟨2, 0, 2, 3, 0, 1, 4, 2, 0, 1, 3, 4⟩,
  ⟨2, 0, 3, 3, 0, 4, 1, 2, 0, 1, 3, 1⟩,
  ⟨2, 0, 4, 3, 0, 3, 3, 2, 0, 1, 2, 3⟩,
  ⟨2, 1, 0, 3, 0, 2, 2, 2, 0, 1, 3, 1⟩,
  ⟨2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 4, 4⟩,
  ⟨2, 1, 2, 4, 1, 0, 4, 1, 0, 1, 1, 4⟩,
  ⟨2, 1, 3, 2, 0, 1, 4, 2, 1, 4, 0, 2⟩,
  ⟨2, 1, 4, 0, 0, 4, 1, 2, 0, 1, 2, 1⟩,
  ⟨2, 2, 0, 3, 0, 4, 1, 2, 0, 1, 2, 3⟩,
  ⟨2, 2, 1, 4, 1, 0, 2, 1, 0, 1, 4, 2⟩,
  ⟨2, 2, 2, 0, 0, 3, 3, 2, 0, 1, 3, 3⟩,
  ⟨2, 2, 3, 1, 1, 0, 3, 1, 0, 1, 1, 2⟩,
  ⟨2, 2, 4, 2, 0, 1, 4, 2, 0, 1, 3, 0⟩,
  ⟨2, 3, 0, 3, 0, 1, 4, 2, 0, 1, 2, 2⟩,
  ⟨2, 3, 1, 2, 0, 3, 3, 2, 1, 2, 0, 2⟩,
  ⟨2, 3, 2, 1, 1, 0, 2, 1, 0, 1, 1, 3⟩,
  ⟨2, 3, 3, 0, 0, 2, 2, 2, 0, 1, 3, 2⟩,
  ⟨2, 3, 4, 4, 1, 0, 3, 1, 0, 1, 4, 3⟩,
  ⟨2, 4, 0, 3, 0, 3, 3, 2, 0, 1, 3, 4⟩,
  ⟨2, 4, 1, 0, 0, 1, 4, 2, 0, 1, 2, 4⟩,
  ⟨2, 4, 2, 2, 0, 2, 2, 2, 0, 1, 2, 0⟩,
  ⟨2, 4, 3, 4, 1, 0, 1, 1, 0, 1, 1, 1⟩,
  ⟨2, 4, 4, 1, 1, 0, 4, 1, 0, 1, 4, 1⟩,
  ⟨3, 0, 0, 2, 4, 1, 1, 3, 0, 1, 3, 0⟩,
  ⟨3, 0, 1, 2, 0, 4, 1, 2, 0, 1, 2, 4⟩,
  ⟨3, 0, 2, 2, 0, 2, 2, 2, 0, 1, 3, 3⟩,
  ⟨3, 0, 3, 2, 0, 3, 3, 2, 0, 1, 3, 2⟩,
  ⟨3, 0, 4, 2, 0, 1, 4, 2, 0, 1, 2, 1⟩,
  ⟨3, 1, 0, 2, 0, 1, 4, 2, 1, 4, 0, 3⟩,
  ⟨3, 1, 1, 4, 0, 2, 2, 2, 0, 1, 2, 4⟩,
  ⟨3, 1, 2, 1, 0, 3, 3, 2, 0, 1, 3, 0⟩,
  ⟨3, 1, 3, 3, 1, 0, 4, 1, 0, 1, 1, 3⟩,
  ⟨3, 1, 4, 0, 1, 0, 1, 1, 0, 1, 4, 3⟩,
  ⟨3, 2, 0, 2, 0, 2, 2, 2, 1, 3, 0, 3⟩,
  ⟨3, 2, 1, 1, 0, 1, 4, 2, 0, 1, 2, 0⟩,
  ⟨3, 2, 2, 0, 1, 0, 3, 1, 0, 1, 1, 4⟩,
  ⟨3, 2, 3, 4, 0, 4, 1, 2, 0, 1, 3, 2⟩,
  ⟨3, 2, 4, 3, 1, 0, 2, 1, 0, 1, 4, 4⟩,
  ⟨3, 3, 0, 2, 0, 3, 3, 2, 1, 2, 0, 3⟩,
  ⟨3, 3, 1, 3, 1, 0, 3, 1, 0, 1, 4, 1⟩,
  ⟨3, 3, 2, 4, 0, 1, 4, 2, 0, 1, 3, 3⟩,
  ⟨3, 3, 3, 0, 1, 0, 2, 1, 0, 1, 1, 1⟩,
  ⟨3, 3, 4, 1, 0, 2, 2, 2, 0, 1, 2, 3⟩,
  ⟨3, 4, 0, 2, 0, 4, 1, 2, 1, 1, 0, 3⟩,
  ⟨3, 4, 1, 0, 1, 0, 4, 1, 0, 1, 4, 2⟩,
  ⟨3, 4, 2, 3, 1, 0, 1, 1, 0, 1, 1, 2⟩,
  ⟨3, 4, 3, 1, 0, 1, 4, 2, 0, 1, 3, 1⟩,
  ⟨3, 4, 4, 4, 0, 3, 3, 2, 0, 1, 2, 1⟩,
  ⟨4, 0, 1, 4, 0, 1, 4, 2, 0, 1, 1, 3⟩,
  ⟨4, 0, 2, 4, 0, 3, 3, 2, 0, 1, 4, 1⟩,
  ⟨4, 0, 3, 4, 0, 2, 2, 2, 0, 1, 4, 4⟩,
  ⟨4, 0, 4, 4, 0, 4, 1, 2, 0, 1, 1, 2⟩,
  ⟨4, 1, 0, 4, 0, 4, 1, 2, 0, 1, 4, 2⟩,
  ⟨4, 1, 1, 3, 0, 3, 3, 2, 0, 1, 4, 0⟩,
  ⟨4, 1, 2, 2, 0, 1, 4, 2, 1, 4, 0, 4⟩,
  ⟨4, 1, 3, 1, 1, 0, 3, 1, 0, 1, 2, 2⟩,
  ⟨4, 1, 4, 0, 1, 0, 2, 1, 0, 1, 3, 2⟩,
  ⟨4, 2, 0, 4, 0, 3, 3, 2, 0, 1, 1, 1⟩,
  ⟨4, 2, 1, 2, 0, 2, 2, 2, 1, 3, 0, 4⟩,
  ⟨4, 2, 2, 0, 1, 0, 1, 1, 0, 1, 2, 1⟩,
  ⟨4, 2, 3, 3, 0, 1, 4, 2, 0, 1, 1, 0⟩,
  ⟨4, 2, 4, 1, 1, 0, 4, 1, 0, 1, 3, 1⟩,
  ⟨4, 3, 0, 4, 0, 2, 2, 2, 0, 1, 1, 4⟩,
  ⟨4, 3, 1, 1, 1, 0, 1, 1, 0, 1, 3, 4⟩,
  ⟨4, 3, 2, 3, 0, 4, 1, 2, 0, 1, 1, 0⟩,
  ⟨4, 3, 3, 0, 1, 0, 4, 1, 0, 1, 2, 4⟩,
  ⟨4, 3, 4, 2, 0, 1, 4, 2, 0, 1, 4, 4⟩,
  ⟨4, 4, 0, 4, 0, 1, 4, 2, 0, 1, 4, 3⟩,
  ⟨4, 4, 1, 0, 1, 0, 3, 1, 0, 1, 3, 3⟩,
  ⟨4, 4, 2, 1, 1, 0, 2, 1, 0, 1, 2, 3⟩,
  ⟨4, 4, 3, 2, 0, 3, 3, 2, 0, 1, 1, 3⟩,
  ⟨4, 4, 4, 3, 0, 2, 2, 2, 0, 1, 4, 0⟩
]

theorem tbl_ok : ∀ r ∈ tbl, r.ok = true := by decide +kernel

theorem tbl_complete : ∀ a b c d : ZMod 5, a * d - b * c = 1 → ¬ (b = 0 ∧ c = 0 ∧ a = d) →
    ∃ r ∈ tbl, r.a1 = a ∧ r.a2 = b ∧ r.a3 = c ∧ r.a4 = d := by decide +kernel

theorem tbl_pow : ∀ r ∈ tbl, (!![r.b1, r.b2; r.b3, r.b4] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ^ 5 = 1 := by
  decide +kernel

open Matrix in
/-- **`SL₂(F₅)` factorisation.**  Every non-central `A ∈ SL₂(F₅)` is `B · (N B⁻¹ N⁻¹)` with
`B` unipotent, `B ≠ 1`, `B⁵ = 1`, and `N ∈ GL₂(F₅)`. -/
theorem sl2_five_factor (A : SpecialLinearGroup (Fin 2) (ZMod 5))
    (hA : A ∉ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 5))) :
    ∃ B : SpecialLinearGroup (Fin 2) (ZMod 5), B ≠ 1 ∧ B ^ 5 = 1 ∧
      ∃ N : GL (Fin 2) (ZMod 5), (A : GL (Fin 2) (ZMod 5)) =
        (B : GL (Fin 2) (ZMod 5)) * (N * (B : GL (Fin 2) (ZMod 5))⁻¹ * N⁻¹) := by
  have hdet := A.2
  rw [det_fin_two] at hdet
  have hnc : ¬ (A.1 0 1 = 0 ∧ A.1 1 0 = 0 ∧ A.1 0 0 = A.1 1 1) := by
    rintro ⟨h1, h2, h3⟩
    apply hA
    rw [SpecialLinearGroup.mem_center_iff]
    refine ⟨A.1 0 0, ?_, ?_⟩
    · rw [h3] at hdet; rw [h1, h2] at hdet; simp at hdet; rw [← h3] at hdet; simpa [sq] using hdet
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  obtain ⟨r, hr, e1, e2, e3, e4⟩ := tbl_complete _ _ _ _ hdet hnc
  have hok := tbl_ok r hr
  simp only [Row.ok, decide_eq_true_eq] at hok
  obtain ⟨hB, hN, htr, hne, q1, q2, q3, q4⟩ := hok
  have hBdet : (!![r.b1, r.b2; r.b3, r.b4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 := by
    rw [det_fin_two]; simpa using hB
  have hNdet : IsUnit (!![r.n1, r.n2; r.n3, r.n4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det := by
    have hu : ∀ x : ZMod 5, x ≠ 0 → IsUnit x := by decide
    rw [det_fin_two]; simpa using hu _ hN
  let B : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![r.b1, r.b2; r.b3, r.b4], hBdet⟩
  let N : GL (Fin 2) (ZMod 5) := Matrix.GeneralLinearGroup.mk'' _ hNdet
  refine ⟨B, ?_, ?_, N, ?_⟩
  · intro h
    have := congrArg (fun M : SpecialLinearGroup (Fin 2) (ZMod 5) => (M : Matrix (Fin 2) (Fin 2) (ZMod 5))) h
    simp only [B, SpecialLinearGroup.coe_one] at this
    have h00 := congrFun (congrFun this 0) 0
    have h01 := congrFun (congrFun this 0) 1
    have h10 := congrFun (congrFun this 1) 0
    simp at h00 h01 h10
    rcases hne with h | h | h <;> contradiction
  · apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one]
    exact tbl_pow r hr
  · have hSv : ∀ M : SpecialLinearGroup (Fin 2) (ZMod 5),
        ((M : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) = M.1 := fun M => rfl
    have hNv : (N : Matrix (Fin 2) (Fin 2) (ZMod 5)) = !![r.n1, r.n2; r.n3, r.n4] := rfl
    have key : (A : GL (Fin 2) (ZMod 5)) * N * (B : GL (Fin 2) (ZMod 5)) =
        (B : GL (Fin 2) (ZMod 5)) * N := by
      apply Units.ext
      change (A.1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * !![r.n1, r.n2; r.n3, r.n4] *
        !![r.b1, r.b2; r.b3, r.b4] = !![r.b1, r.b2; r.b3, r.b4] * !![r.n1, r.n2; r.n3, r.n4]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ← e1, ← e2, ← e3, ← e4]
      <;> first | exact q1 | exact q2 | exact q3 | exact q4
    calc (A : GL (Fin 2) (ZMod 5)) = ((A : GL (Fin 2) (ZMod 5)) * N * (B : GL (Fin 2) (ZMod 5))) *
          (B : GL (Fin 2) (ZMod 5))⁻¹ * N⁻¹ := by group
      _ = _ := by rw [key]; group

open Matrix in
/-- every `N ∈ GL₂(F₅)` is `diag(d,1) · m` with `d = det N` and `m ∈ SL₂(F₅)` -/
theorem gl_eq_diag_mul (N : GL (Fin 2) (ZMod 5)) :
    ∃ (d : (ZMod 5)ˣ) (m : SpecialLinearGroup (Fin 2) (ZMod 5)),
      (N : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
        !![(d : ZMod 5), 0; 0, 1] * (m : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  set d : (ZMod 5)ˣ := Matrix.GeneralLinearGroup.det N with hd
  have hdet : (N : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = d := by
    rw [hd]; exact (Matrix.GeneralLinearGroup.val_det_apply N).symm
  have hm : (!![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1] * (N : Matrix (Fin 2) (Fin 2) (ZMod 5))).det = 1 := by
    rw [det_mul, hdet, det_fin_two]
    simp
  refine ⟨d, ⟨_, hm⟩, ?_⟩
  change (N : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
    !![(d : ZMod 5), 0; 0, 1] * (!![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1] *
      (N : Matrix (Fin 2) (Fin 2) (ZMod 5)))
  rw [← Matrix.mul_assoc]
  have : (!![(d : ZMod 5), 0; 0, 1] * !![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.one_mul]

open Matrix in
/-- every `N ∈ GL₂(F₅)` is `m · diag(d,1)` with `d = det N` and `m ∈ SL₂(F₅)` -/
theorem gl_eq_mul_diag (N : GL (Fin 2) (ZMod 5)) :
    ∃ (d : (ZMod 5)ˣ) (m : SpecialLinearGroup (Fin 2) (ZMod 5)),
      (N : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
        (m : Matrix (Fin 2) (Fin 2) (ZMod 5)) * !![(d : ZMod 5), 0; 0, 1] := by
  set d : (ZMod 5)ˣ := Matrix.GeneralLinearGroup.det N with hd
  have hdet : (N : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = d := by
    rw [hd]; exact (Matrix.GeneralLinearGroup.val_det_apply N).symm
  have hm : ((N : Matrix (Fin 2) (Fin 2) (ZMod 5)) * !![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1]).det = 1 := by
    rw [det_mul, hdet, det_fin_two]
    simp
  refine ⟨d, ⟨_, hm⟩, ?_⟩
  change (N : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
    ((N : Matrix (Fin 2) (Fin 2) (ZMod 5)) * !![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1]) *
      !![(d : ZMod 5), 0; 0, 1]
  rw [Matrix.mul_assoc]
  have : (!![((d⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1] * !![(d : ZMod 5), 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.mul_one]

end CFSG.LeanEval.Ore.TwistedE6Core.SL2Five
