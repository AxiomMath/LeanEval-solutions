module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.ZMod.Basic

/-!
# Finite check over `F₅` for the mixed tower: `Q = [[1,u],[l,1+lu]]`, `lu ≠ 0`
-/

public section

namespace CFSG.LeanEval.Ore

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gow5_zmod : ∀ l u : ZMod 5, l ≠ 0 → u ≠ 0 →
    ∃ a b c d : ZMod 5, a + d = 3 ∧ a * d - b * c = 4 ∧ c ≠ 0 ∧ l * u * a - u * c - l * b = 0 ∧ c - l * a ≠ 0 := by
  decide +kernel

theorem gow5 {K : Type} [Field K] [Finite K] (hK : Nat.card K = 5) (l u : K) (hl : l ≠ 0) (hu : u ≠ 0) :
    ∃ a b c d : K, a + d = 3 ∧ a * d - b * c = 4 ∧ c ≠ 0 ∧ l * u * a - u * c - l * b = 0 ∧ c - l * a ≠ 0 := by
  classical
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card (ZMod 5) := by
    rw [← Nat.card_eq_fintype_card, hK]; simp
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let φ : K ≃+* ZMod 5 := FiniteField.ringEquivOfCardEq hc
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := gow5_zmod (φ l) (φ u) (by simpa using hl) (by simpa using hu)
  refine ⟨φ.symm a, φ.symm b, φ.symm c, φ.symm d, ?_, ?_, ?_, ?_, ?_⟩
  · apply φ.injective
    simpa [map_ofNat] using h1
  · apply φ.injective
    simpa [map_ofNat] using h2
  · intro h; apply h3; simpa using congrArg φ h
  · apply φ.injective
    simpa [map_ofNat] using h4
  · intro h; apply h5; simpa using congrArg φ h

end CFSG.LeanEval.Ore
