module

public import LeanEval.Ore.Lie.POmegaOdd.PivotMain
public import LeanEval.Ore.Lie.POmegaOdd.PivotBridge

/-!
# Pivot existence for `SpinKer`

Every `g ∈ SpinKer_{n+1}` is `O`-conjugate to an element with `B(g e₁, f₁) = 1`.  Depends (only) on
the bridge facts `spinKer_det_one`, `spinKer_rank1_square` and `spinKer_conj` of `SpinKer.lean`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] [Finite K]

theorem exists_pivot_spinKer (n : ℕ) (h2 : (2 : K) ≠ 0) {g : GL (Ix (n + 1)) K}
    (hg : g ∈ spinKer h2 (n + 1)) :
    ∃ k ∈ IsoGrp (StatedQuadOdd (n + 1) K), Bf (act (k * g * k⁻¹) (e1 n)) (f1 n) = 1 := by
  have hgO := spinKer_le_iso h2 _ hg
  have hdet := spinKer_det_one h2 _ hg
  have hconj : ∀ h₂ ∈ IsoGrp (StatedQuadOdd (n + 1) K), h₂⁻¹ * g * h₂ ∈ spinKer h2 (n + 1) := by
    intro h₂ hh₂
    have := spinKer_conj h2 (n + 1) (Subgroup.inv_mem _ hh₂) hg
    rwa [inv_inv] at this
  have hQ : ∀ h₂ ∈ IsoGrp (StatedQuadOdd (n + 1) K),
      StatedQuadOdd (n + 1) K (act (h₂⁻¹ * g * h₂) (e1 n)) = 0 := by
    intro h₂ hh₂
    rw [Q_act_of_mem (spinKer_le_iso h2 _ (hconj h₂ hh₂)), Q_e1]
  obtain ⟨h, hh, hp⟩ : ∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), pivotVal g h = 1 := by
    refine exists_pivot_core h2 hgO hdet fun h₂ hh₂ => ?_
    cases n with
    | zero =>
      refine step_rank1 (hQ h₂ hh₂) fun hne => ?_
      exact spinKer_rank1_square h2 (hconj h₂ hh₂) Q_e1 hne
    | succ m => exact step_ge2 h2 (hQ h₂ hh₂)
  exact ⟨h⁻¹, Subgroup.inv_mem _ hh, by rw [pivot_conj hh]; exact hp⟩

end CFSG.LeanEval.Ore
