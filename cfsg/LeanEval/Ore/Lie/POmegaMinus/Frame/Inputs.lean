module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Pivot
public import LeanEval.Ore.Lie.POmegaMinus.Base.Main
public import LeanEval.Ore.Lie.POmegaMinus.Frame.B1
public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegMain

/-!
# Sorried inputs of the `frame_exists` induction (to be dispatched)

* `frame_base_one` — base case `m = 1` (`Ω⁻₄ ≅ PSL₂(q²)`): every non-scalar element is conjugate to
  `zlow(w₁)·zup(w₂)`  (the Schur complement on the anisotropic plane is `1`).
* `exists_pivot_not_neg` — Stage-2-style avoidance: a pivot-`1` conjugate whose Schur complement is not `-1`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {K : Type} [Field K]

theorem frame_base_one [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (g : GL (Idx 1) K) (hg : g ∈ OmegaM 1 K b c) (hgZ : g ∉ StatedScalars (Idx 1) K) :
    ∃ k ∈ IsoG (Q 1 K b c), ∃ (w₁ w₂ : Idx 1 → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
      (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0),
      k * g * k⁻¹ = zlow b c w₁ h₁ * zup b c w₂ h₂ :=
  base_zlow_zup K b c hbc g hg hgZ

theorem exists_pivot_not_neg [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hK : 3 ≤ Nat.card K) {m : ℕ} (hm : 1 ≤ m) (g : GL (Idx (m + 1)) K)
    (hgI : g ∈ IsoG (Q (m + 1) K b c)) (hgZ : g ∉ StatedScalars (Idx (m + 1)) K) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), Bf b c (act (k * g * k⁻¹) (E0 m)) (F0 m) = 1 ∧
      ((2 : K) ≠ 0 → ∀ (w₁ w₂ : Idx (m + 1) → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
        (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) (G : GL (Idx m) K),
        k * g * k⁻¹ = zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ → G ≠ -1) := by
  exact exists_pivot_not_neg_proof b c hbc hK hm g hgI hgZ

end CFSG.LeanEval.Ore.OmegaMinus
