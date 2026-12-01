module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import LeanEval.Ore.Lie.PSL.Sourour
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.BaseMain
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.StepConv
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiDef
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiThreeNC
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiS1
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Quad
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodX

/-!
# The two sorried "step" lemmas of the strengthened Sourour induction for `|K| ≥ 4`

Numerics (python, exhaustive over class representatives for `q ∈ {4,5}`, `N = 3`, all `ρ, κ`;
sampled for `N = 4`, `q = 4, 5` and `q = 7`, `N = 3`) support both.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- Base case (size 2): `A ∈ SL_2(K)` with `tr A ≠ 2`, non-scalar.  Choose `y` with `y, Ay` independent,
`ρ y ≠ 0`, `(A - 1) y ∉ K κ` (at most 4 bad lines among `q + 1 ≥ 5`). -/
theorem base_ge4 (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix (Fin 2) (Fin 2) K) (hA : GoodMat A) (hdet : A.det = 1)
    (ρ κ : Fin 2 → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (l u : K), l ≠ 0 ∧ u ≠ 0 ∧
      A = (P : Matrix (Fin 2) (Fin 2) K) * (!![1, 0; l, 1] * !![1, u; 0, 1]) *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) ∧
      (ρ ᵥ* (P : Matrix (Fin 2) (Fin 2) K)) 0 ≠ 0 ∧ ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) *ᵥ κ) 0 ≠ 0 :=
  base_ge4_main K h4 A hA hdet ρ κ hρ hκ

/-- The Sourour data. -/
theorem exists_xphi (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) (m : ℕ) (hm : 2 ≤ m)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (hA : GoodMat A) (hdet : A.det = 1)
    (ρ κ : Fin (m+1) → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  by_cases hG : ∃ x : Fin (m+1) → K,
      LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)]
  · obtain ⟨x, hx, hρx, hκx⟩ := exists_good_x K h4 (by omega) A hA hG ρ κ hρ hκ
    exact xphi_of_x3 K h4 (by omega) A hA ρ κ x hx hρx hκx
  · have hnc : ∀ x : Fin (m+1) → K,
        ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)] :=
      fun x hx => hG ⟨x, hx⟩
    rcases Nat.lt_or_ge m 3 with h | h
    · have : m = 2 := by omega
      subst this
      exact xphi_three_noncyclic K h4 A hA hdet hnc ρ κ hρ hκ
    · exact xphi_quadratic_ge_four' K h4 (by omega) A hA hdet hnc ρ κ hρ hκ

theorem step_ge4 (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) (m : ℕ) (hm : 2 ≤ m)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (hA : GoodMat A) (hdet : A.det = 1)
    (ρ κ : Fin (m+1) → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) :
    ∃ (B : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K),
      A = (B : Matrix (Fin (m+1)) (Fin (m+1)) K) * blk 1 r c D * (↑B⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) ∧
      r ≠ 0 ∧ c ≠ 0 ∧ GoodMat (D - vecMulVec c r) ∧
      (ρ ᵥ* (B : Matrix (Fin (m+1)) (Fin (m+1)) K)) 0 ≠ 0 ∧
      ((↑B⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) *ᵥ κ) 0 ≠ 0 := by
  obtain ⟨x, φ, w1, w2, w3, hx, hν, hind, hr, hρx, hκφ, h1, h2, h3, hi, hn⟩ :=
    exists_xphi K h4 m hm A hA hdet ρ κ hρ hκ
  exact step_of_xphi A ρ κ x φ hx hν hind hr hρx hκφ w1 w2 w3 h1 h2 h3 hi hn

end CFSG.LeanEval.Ore
