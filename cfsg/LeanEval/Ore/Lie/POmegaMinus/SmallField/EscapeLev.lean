module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeSym
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeLev2

/-!
# Escape, case `um = up = 1` (`H = Lev(R)`): first conjugate by a `Q⁻` Eichler element `E(f_y, a_β)`, `aᵀy = 1`,
which gives a cell element with the same `R` and `um ≠ 1`; then apply `escape_main`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem escape_lev (hK2 : Nat.card K = 2) (hm : 5 ≤ m) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K))
    (hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1)
    (hum : tAE (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tFE (H : Matrix (Idx m) (Idx m) K) = 0)
    (hup : tEA (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tEF (H : Matrix (Idx m) (Idx m) K) = 0) :
    ∃ c : GL (Idx m) K, c ∈ Iso m K 1 1 ∧ CellB ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      (tEE ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank ≠ 1 := by
  obtain ⟨g, hg, hC1, hr1, hne⟩ := lev_step hK2 H hI hC hr hum hup
  have hI1 : g⁻¹ * H * g ∈ Iso m K 1 1 :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hI) hg
  obtain ⟨c', hc', hC', hr'⟩ := escape_main hK2 hm _ hI1 hC1 hr1 hne
  have e : (g * c')⁻¹ * H * (g * c') = c'⁻¹ * (g⁻¹ * H * g) * c' := by group
  exact ⟨g * c', Subgroup.mul_mem _ hg hc', by rw [e]; exact hC', by rw [e]; exact hr'⟩

theorem block_escape (hK2 : Nat.card K = 2) (hm : 5 ≤ m) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K))
    (hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1) :
    ∃ c : GL (Idx m) K, c ∈ Iso m K 1 1 ∧ CellB ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      (tEE ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank ≠ 1 := by
  by_cases hum : tAE (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tFE (H : Matrix (Idx m) (Idx m) K) = 0
  · by_cases hup : tEA (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tEF (H : Matrix (Idx m) (Idx m) K) = 0
    · exact escape_lev hK2 hm H hI hC hr hum hup
    · exact escape_sym hK2 hm H hI hC hr hup
  · exact escape_main hK2 hm H hI hC hr hum

end CFSG.LeanEval.Ore.OmegaMinus
