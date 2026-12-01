module

public import LeanEval.Ore.Lie.PSU.Small.Assembly
public import LeanEval.Ore.Lie.PSU.Small.Cell30
public import LeanEval.Ore.Lie.PSU.Small.Cell13
public import LeanEval.Ore.Lie.PSU.Small.Cell26

/-!
# Odd-`n` assembly for the small-`q` case of `PSU_n(q)` (conditional on S-P3 for odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- S-P3 for odd `n = m + 1 + m`. -/
@[expose] def LeviFactorOdd (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ (l : GL (Fin m) K) (d : Kˣ), (d : K) * σ d = 1 →
    (l : Matrix (Fin m) (Fin m) K).det * d = σ (l : Matrix (Fin m) (Fin m) K).det →
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l d)

theorem odd_isCommIn (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (hS3 : LeviFactorOdd σ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m)) :
    IsCommIn (SUn σ (m + 1 + m)) g := by
  refine isCommIn_of_cell (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m)
    (L := {p : GL (Fin m) K × Kˣ // (p.2 : K) * σ p.2 = 1 ∧
      (p.1 : Matrix (Fin m) (Fin m) K).det * p.2 = σ (p.1 : Matrix (Fin m) (Fin m) K).det})
    radUO_le_SUn radVO_le_SUn (fun p => levEltO σ m (Subtype.val p).1 (Subtype.val p).2)
    ?_ (fun p => hS3 (Subtype.val p).1 (Subtype.val p).2 p.2.1 p.2.2) g hg
  intro g hg
  obtain ⟨z, hz, hu⟩ := cell_odd hσ hne g hg.1
  have hzg : z * g * z⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ (m + 1 + m)).mul_mem ((SUn σ (m + 1 + m)).mul_mem hz hg) ((SUn σ (m + 1 + m)).inv_mem hz)
  obtain ⟨x, hx, y, hy, l, d, hd, hl, hdet⟩ := ldu_odd hσ _ hzg hu
  exact ⟨z, hz, x, hx, y, hy, ⟨(l, d), hd, hdet⟩, hl⟩

end CFSG.LeanEval.Ore.SUn.Cell
