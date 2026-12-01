module

public import LeanEval.Ore.Lie.GLCore.Split2CTab6
public import LeanEval.Ore.Lie.GLCore.Split2CTab7
public import LeanEval.Ore.Lie.GLCore.Split2RegB
public import LeanEval.Ore.Lie.GLCore.Split2RegA7
public import LeanEval.Ore.Lie.GLCore.Split2Exc2
public import LeanEval.Ore.Lie.GLCore.Split2A6Cases
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# split_two: existence of frames (OPEN; see `SPLIT2_PROOF.md` §3-§5)

`frame2_exists`: for `N = 3 + n ≥ 6`, every invertible `A` over `𝔽₂` with `rank (A - 1) ≥ 2` has a frame
for all nonzero `c0, r0`, except in the two exceptional classes at `N = 6`
(`X1`: `A² + A + 1 = 0`;  `X2`: `(A-1)² = 0` and `rank (A-1) = 3`), for which `S = 1` is used
(`split2_biorth_exc`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

/-- **Regime A, `N = 6`** (`dim ker (A-1) ≥ 2`, `n = 3`): the finer counting case
(`(k,ρ) ∈ {(2,4),(3,3),(4,2)}`, SPLIT2_PROOF.md §4.1).  The `N ≥ 7` case is `frame2_regA7`. -/
theorem frame2_regA6 [Finite K] (hK : Nat.card K = 2)
    (A : Matrix (Fin (3 + 3)) (Fin (3 + 3)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hexc : ¬ Exc2 A) (hker : 2 ≤ Module.finrank K (LinearMap.ker (Tl A)))
    (c0 r0 : Fin (3 + 3) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + 3) → K)) (u : Fin 2 → (Fin (3 + 3) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  have hrn := rn6 A
  have hρ2 : 2 ≤ Module.finrank K (LinearMap.range (Tl A)) := hA
  have hcases : (Module.finrank K (LinearMap.ker (Tl A)) = 2 ∧ Module.finrank K (LinearMap.range (Tl A)) = 4) ∨
      (Module.finrank K (LinearMap.ker (Tl A)) = 3 ∧ Module.finrank K (LinearMap.range (Tl A)) = 3) ∨
      (Module.finrank K (LinearMap.ker (Tl A)) = 4 ∧ Module.finrank K (LinearMap.range (Tl A)) = 2) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact frame6_24 hK A hdet c0 r0 hc hr h1 h2
  · exact frame6_33 hK A hdet hexc c0 r0 hc hr h1 h2
  · exact frame6_42 hK A hdet c0 r0 hc hr h1 h2

/-- **Regime A** (`dim ker (A-1) ≥ 2`): `x₂, x₃ ∈ ker (A-1)`, `x₁` generic (SPLIT2_PROOF.md §4.1). -/
theorem frame2_regA [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hexc : ¬ Exc2 A) (hker : 2 ≤ Module.finrank K (LinearMap.ker (Tl A)))
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  by_cases h4 : 4 ≤ n
  · exact frame2_regA7 hK n h4 A hdet hA hker c0 r0 hc hr
  · obtain rfl : n = 3 := by omega
    exact frame2_regA6 hK A hdet hA hexc hker c0 r0 hc hr

/-- **Regime C** (`dim ker (A-1) ≤ 1`, `N ∈ {6, 7}`) (SPLIT2_PROOF.md §4.3). -/
theorem frame2_regC [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn3 : 3 ≤ n) (hn : n ≤ 4)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hexc : ¬ Exc2 A) (hker : Module.finrank K (LinearMap.ker (Tl A)) ≤ 1)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  classical
  have hexc' : ¬ (3 + n = 6 ∧ A * A + A + 1 = 0) := fun h => hexc ⟨h.1, Or.inl h.2⟩
  interval_cases n
  · exact regC_assembly hK (3 + 3) htab6 A hdet hker hexc' c0 r0 hc hr
  · exact regC_assembly hK (3 + 4) htab7 A hdet hker hexc' c0 r0 hc hr

theorem frame2_exists [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (hexc : ¬ Exc2 A) (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin (3 + n) → K)) (u : Fin 2 → (Fin (3 + n) → K)),
      IsFrame2 A A⁻¹ c0 r0 x u := by
  by_cases hk : Module.finrank K (LinearMap.ker (Tl A)) ≤ 1
  · by_cases h5 : 5 ≤ n
    · exact frame2_regB hK n h5 A hdet hk c0 r0 hc hr
    · exact frame2_regC hK n hn (by omega) A hdet hA hexc hk c0 r0 hc hr
  · exact frame2_regA hK n hn A hdet hA hexc (by omega) c0 r0 hc hr

end CFSG.LeanEval.Ore.GLCore
