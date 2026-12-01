module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.BaseGow
public import LeanEval.Ore.Lie.GLCore.BaseT_two_three
public import LeanEval.Ore.Lie.GLCore.BaseT_two_four
public import LeanEval.Ore.Lie.GLCore.BaseT_two_five
public import LeanEval.Ore.Lie.GLCore.BaseT_three_two
public import LeanEval.Ore.Lie.GLCore.BaseT_three_three
public import LeanEval.Ore.Lie.GLCore.BaseT_three_four
public import LeanEval.Ore.Lie.GLCore.BaseT_three_four_plus
public import LeanEval.Ore.Lie.GLCore.BaseT_three_three_minus
public import LeanEval.Ore.Lie.GLCore.BaseOddMain

/-!
# Base cases (finite computations): products of two irreducible-charpoly classes

* `q = 2`, `φ = X³+X+1`: every `A ∈ SL₃(𝔽₂)` that is not a transvection is `B * E` with `B`, `E⁻¹`
  of charpoly `φ` (147 of the 168 elements; the 21 transvections are not, by the rank-one argument).
* `q = 3`, `φ = X²+X-1` (roots of order 8): every `A ∈ SL₂(𝔽₃)` except `-1` and the 8 transvections
  (15 elements).
* `q = 2`, `ψ = X⁴+X+1`, `ψ' = X⁵+X²+1` (bottoms of towers without eigenvalue 1): every
  non-transvection `A ∈ SL₄(𝔽₂)`, resp. `SL₅(𝔽₂)` (use class representatives + `conj_of_family`).
* `q = 3`, `ψ = X⁴+X-1`: every `A ∈ SL₄(𝔽₃)` except `-1` and transvections.
* `q = 3`, `χ = X³-X-1`: every non-transvection `A ∈ SL₃(𝔽₃)`.
* `q = 3`, odd tower: every non-transvection `A ∈ SL₃(𝔽₃)` with all side conditions for `φ (X+1)`.
Numerics: `numerics/glcore/`.  Prove over `ZMod p` by `decide` (witness tables) and transfer to any
field with `p` elements.  In dimension `deg φ` the φ-side conditions are trivial (`phiFact_of_cycFact_irr`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem gow_two_three (hK : Nat.card K = 2) (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 3 + X + 1 : K[X]) A :=
  gow_of_table Nat.prime_two hK [1, 1, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1] (by decide) ents_two_three glob_two_three table_two_three A hA (Or.inr noneg_two_three) htr

theorem gow_three_two (hK : Nat.card K = 3) (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det = 1)
    (hneg : A ≠ -1) (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 2 + X - 1 : K[X]) A :=
  gow_of_table Nat.prime_three hK [-1, 1, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1, 2] (by decide) ents_three_two glob_three_two table_three_two A hA (Or.inl hneg) htr

theorem gow_two_four (hK : Nat.card K = 2) (A : Matrix (Fin 4) (Fin 4) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 4 + X + 1 : K[X]) A :=
  gow_of_table Nat.prime_two hK [1, 1, 0, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1] (by decide) ents_two_four glob_two_four table_two_four A hA (Or.inr noneg_two_four) htr

theorem gow_two_five (hK : Nat.card K = 2) (A : Matrix (Fin 5) (Fin 5) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 5 + X ^ 2 + 1 : K[X]) A :=
  gow_of_table Nat.prime_two hK [1, 0, 1, 0, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1] (by decide) ents_two_five glob_two_five table_two_five A hA (Or.inr noneg_two_five) htr

theorem gow_three_four (hK : Nat.card K = 3) (A : Matrix (Fin 4) (Fin 4) K) (hA : A.det = 1)
    (hneg : A ≠ -1) (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 4 + X - 1 : K[X]) A :=
  gow_of_table Nat.prime_three hK [-1, 1, 0, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1, 2] (by decide) ents_three_four glob_three_four table_three_four A hA (Or.inl hneg) htr

/-- q = 3, `χ = X³-X-1` (roots of order 13; odd bottom without eigenvalue `±1`). -/
theorem gow_three_three (hK : Nat.card K = 3) (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 3 - X - 1 : K[X]) A :=
  gow_of_table Nat.prime_three hK [-1, -1, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1, 2] (by decide) ents_three_three glob_three_three table_three_three A hA (Or.inr noneg_three_three) htr

/-- q = 3, `X⁴+X³-X+1` (roots of order 20). -/
theorem gow_three_four_plus (hK : Nat.card K = 3) (A : Matrix (Fin 4) (Fin 4) K) (hA : A.det = 1)
    (hneg : A ≠ -1) (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 4 + X ^ 3 - X + 1 : K[X]) A :=
  gow_of_table Nat.prime_three hK [1, -1, 0, 1, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1, 2] (by decide) ents_three_four_plus glob_three_four_plus table_three_four_plus A hA (Or.inl hneg) htr

/-- q = 3, `X³-X+1` (roots of order 26). -/
theorem gow_three_three_minus (hK : Nat.card K = 3) (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) : CycFact (X ^ 3 - X + 1 : K[X]) A :=
  gow_of_table Nat.prime_three hK [1, -1, 0, 1] _ (by monicity!) (by compute_degree!) (fun F => by simp [listPoly]; try ring)
    [0, 1, 2] (by decide) ents_three_three_minus glob_three_three_minus table_three_three_minus A hA (Or.inr noneg_three_three_minus) htr

/-- q = 3 odd-tower base, with all side conditions (every non-transvection of `SL₃(𝔽₃)`; for transvections
sampling found 4 of 676 side pairs `(c0, r0)` uncovered). -/
theorem base_three_odd (hK : Nat.card K = 3) (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det = 1)
    (htr : A = 1 ∨ 2 ≤ (A - 1).rank) (c0 r0 : Fin 3 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    PhiFact (X ^ 2 + X - 1 : K[X]) ((X ^ 2 + X - 1) * (X + 1)) A c0 r0 := by
  exact base_three_odd_main hK A hA htr c0 r0 hc hr

/-- In dimension `deg φ` the side conditions are automatic: `φ(B) = 0` and `φ(E⁻¹) = 0`. -/
theorem phiFact_of_cycFact_irr {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : K[X]}
    {A : Matrix ι ι K} (h : CycFact φ A) (c0 r0 : ι → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    PhiFact φ φ A c0 r0 := by
  obtain ⟨B, E, hE, hA, hB, hE'⟩ := h
  have hB0 : aeval B φ = 0 := hB.2 ▸ minpoly.aeval K B
  have hE0 : aeval E⁻¹ φ = 0 := hE'.2 ▸ minpoly.aeval K E⁻¹
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  refine ⟨B, E, hE, hA, hB, hE', ?_, Pi.single i 1, ?_, ?_⟩
  · intro v hv
    rw [hB0, Matrix.zero_mulVec] at hv
    exact hc hv.symm
  · rw [hE0, Matrix.zero_mulVec]
  · simpa using hi

end CFSG.LeanEval.Ore.GLCore
