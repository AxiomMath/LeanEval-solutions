module

public import LeanEval.Ore.Lie.PSU.Small.Assembly
public import LeanEval.Ore.Lie.PSU.Small.Cell21

/-!
# Even-`n` assembly for the small-`q` case of `PSU_n(q)`

Conditional on the unitary Levi factorisation (S-P3, hypothesis `hS3`): every element of
`SU_{m+m}` is a commutator of unitary matrices.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- S-P3 for even `n = m + m`: regularity data for every Levi element lying in `SU`. -/
@[expose] def LeviFactorEven (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ l : GL (Fin m) K, (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det →
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l)

theorem even_isCommIn (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (hS3 : LeviFactorEven σ m)
    (g : GL (Fin (m + m)) K) (hg : g ∈ SUn σ (m + m)) : IsCommIn (SUn σ (m + m)) g := by
  obtain ⟨c, hc0, hc⟩ := exists_skew_const hσ hne
  refine isCommIn_of_cell (SUn σ (m + m)) (radU σ m) (radV σ m) (L := {l : GL (Fin m) K // (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det})
    (radU_le_SUn hσ) (radV_le_SUn hσ) (fun l => levElt σ m (Subtype.val l)) ?_ (fun l => hS3 (Subtype.val l) l.2) g hg
  intro g hg
  obtain ⟨z, hz, hu⟩ := cell_even hσ c hc0 hc g hg.1
  have hzg : z * g * z⁻¹ ∈ SUn σ (m + m) :=
    (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem hz hg) ((SUn σ (m + m)).inv_mem hz)
  obtain ⟨x, hx, y, hy, l, hl, hdet⟩ := ldu_even hσ _ hzg hu
  exact ⟨z, hz, x, hx, y, hy, ⟨l, hdet⟩, hl⟩

end CFSG.LeanEval.Ore.SUn.Cell
