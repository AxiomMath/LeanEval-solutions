module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.TwistedPointCountDeficit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Actual finite-map fibers with the twist point-count normalization. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical

/-- The twist count is the group cardinality times the size of the corresponding fiber. -/
noncomputable def twistedFiberCount {A G : Type*} [Fintype A] [Fintype G]
    (f : A → G) (g : G) : ℕ :=
  Fintype.card G * Fintype.card {a : A // f a=g}

/-- The actual normalized twist counts have the exact required total. -/
theorem sum_twistedFiberCount {A G : Type*} [Fintype A] [Fintype G] (f : A → G) :
    (∑ g, twistedFiberCount f g) = Fintype.card G * Fintype.card A := by
  simp only [twistedFiberCount,←Finset.mul_sum]
  congr 1
  calc
    _ = ∑ g : G, ∑ _a : {a : A // f a=g}, (1 : ℕ) := by simp
    _ = ∑ _a : A, (1 : ℕ) := Fintype.sum_fiberwise' f (fun _ => (1 : ℕ))
    _ = _ := by simp

/-- Grouping an actual weighted sum into fibers gives the exact normalized count expression. -/
theorem normalized_twistedFiberCount_eq_sum {A G : Type*} [Fintype A] [Fintype G]
    [Nonempty G] (f : A → G) (w : G → ℂ) :
    (Fintype.card G : ℂ)⁻¹*(∑ g, w g*(twistedFiberCount f g : ℂ)) = ∑ a, w (f a) := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.mul_sum]
  calc
    _ = ∑ g, w g*(Fintype.card {a : A // f a=g} : ℂ) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [twistedFiberCount,Nat.cast_mul]
      calc
        _ = ((Fintype.card G : ℂ)⁻¹*(Fintype.card G : ℂ))*
            (w g*(Fintype.card {a : A // f a=g} : ℂ)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hc,one_mul]
    _ = ∑ g : G, ∑ _a : {a : A // f a=g}, w g := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    _ = _ := Fintype.sum_fiberwise' f w

/-- One-sided twist bounds give cancellation in an actual finite-map character sum. -/
theorem norm_character_fiber_sum_le_sqrt {A G : Type*} [Fintype A] [Group G] [Fintype G]
    (f : A → G) (χ : G →* ℂ) (hχ : χ≠1) {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (twistedFiberCount f g : ℝ) ≤ Q+c*Real.sqrt Q)
    (hbase : Q-d ≤ (Fintype.card A : ℝ)) :
    ‖∑ a, χ (f a)‖ ≤ (c+d)*Real.sqrt Q := by
  rw [←normalized_twistedFiberCount_eq_sum f χ]
  have ht : (∑ g, (twistedFiberCount f g : ℝ)) =
      (Fintype.card G : ℝ)*(Fintype.card A : ℝ) := by
    exact_mod_cast sum_twistedFiberCount f
  simpa only [Complex.ofReal_natCast] using
    norm_normalized_character_count_le_sqrt χ hχ (fun g => (twistedFiberCount f g : ℝ))
      hQ hd ht hupper hbase

end ChowlaAndTwinPrimeOverFqT
