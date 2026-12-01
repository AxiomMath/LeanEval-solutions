module
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveHeightExhaustion
open MeasureTheory

def lower (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
def upper (n : ℕ) : ℝ := n+1

theorem lower_pos (n : ℕ) : 0 < lower n := by unfold lower; positivity

theorem lower_le_upper (n : ℕ) : lower n ≤ upper n := by
  have hn : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (0:ℝ) < n+1 := by positivity
  unfold lower upper
  apply le_trans ((div_le_one hp).mpr hn)
  exact hn

/-- Countably many actual compact bands exhaust every positive height. -/
theorem iUnion_eq : (⋃ n : ℕ, Set.Icc (lower n) (upper n)) = Set.Ioi (0:ℝ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    exact (lower_pos n).trans_le hn.1
  · intro hy
    obtain ⟨n,hn⟩ := exists_nat_ge (max y (1/y))
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_,?_⟩
    · unfold lower
      apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
      have hh : 1/y ≤ (n:ℝ)+1 := le_trans (le_max_right _ _) (le_trans hn (by linarith))
      have hm := (div_le_iff₀ hy).mp hh
      nlinarith
    · exact le_trans (le_trans (le_max_left _ _) hn) (by unfold upper; linarith)

theorem ae_iff (p : ℝ → Prop) :
    (∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), p y) ↔
      ∀ n : ℕ, ∀ᵐ y ∂volume.restrict (Set.Icc (lower n) (upper n)), p y := by
  rw [← iUnion_eq,ae_restrict_iUnion_iff]

end DirichletWeylBound.PositiveHeightExhaustion
