module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanEval.Ore.Lie.RCF.Basic

/-!
# Rational canonical form (block-diagonal companion matrices)

`compM l` is the (ℕ-indexed) block diagonal matrix whose blocks are the companion matrices of the
monic polynomials with low-to-high coefficient lists `c ∈ l` (the leading coefficient 1 is implicit).
`exists_compM_conj`: every square matrix over a field is similar to `compM l` for some list `l` of
nonempty coefficient lists of total length `e`.  Used to turn class-representative tables over `ZMod p`
into statements about all matrices (`Base.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

/-- companion matrix (columns `e_{j+1}`, last column `-coeffs`) of the monic polynomial with
coefficient list `c` (low to high, leading `1` omitted), as an ℕ-indexed array. -/
@[expose] def compBlk {R : Type*} [Zero R] [One R] [Neg R] (c : List R) (i j : ℕ) : R :=
  if j + 1 = c.length then -(c.getD i 0) else if i = j + 1 then 1 else 0

/-- block diagonal of companion matrices. -/
@[expose] def compM {R : Type*} [Zero R] [One R] [Neg R] : List (List R) → ℕ → ℕ → R
  | [], _, _ => 0
  | c :: l, i, j =>
    if i < c.length ∧ j < c.length then compBlk c i j
    else if c.length ≤ i ∧ c.length ≤ j then compM l (i - c.length) (j - c.length) else 0

theorem compM_eq_bdEntry {K : Type*} [Field K] (L : List (List K)) :
    ∀ i j, compM L i j = RCF.bdEntry L i j := by
  induction L with
  | nil => intro i j; simp [compM, RCF.bdEntry]
  | cons c L ih =>
    intro i j
    simp only [compM, RCF.bdEntry]
    split_ifs with h1 h2
    · obtain ⟨hi, hj⟩ := h1
      unfold compBlk RCF.compEntry
      by_cases h4 : j + 1 = c.length
      · have h3 : i ≠ j + 1 := by omega
        simp only [if_pos h4, if_neg h3]
      · simp [h4]
    · exact ih _ _
    · rfl

/-- Rational canonical form (existence), from `RCF.exists_conj_bdMat`. -/
theorem exists_compM_conj {K : Type*} [Field K] {e : ℕ} (A : Matrix (Fin e) (Fin e) K) :
    ∃ l : List (List K), (l.map List.length).sum = e ∧ (∀ c ∈ l, c ≠ []) ∧
      ∃ P Pi : Matrix (Fin e) (Fin e) K, P * Pi = 1 ∧ Pi * P = 1 ∧
        P * A * Pi = Matrix.of (fun i j : Fin e => compM l i j) := by
  obtain ⟨L, hne, hs, T, Ti, h1, h2, h3⟩ := RCF.exists_conj_bdMat A
  refine ⟨L, hs, hne, T, Ti, h1, h2, ?_⟩
  rw [h3]; ext i j; simp [RCF.bdMat, compM_eq_bdEntry]

end CFSG.LeanEval.Ore.GLCore
