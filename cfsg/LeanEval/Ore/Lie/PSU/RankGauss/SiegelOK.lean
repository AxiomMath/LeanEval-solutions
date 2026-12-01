module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelAlg
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelMem

/-!
# SU₆ Siegel cell: the admissible cores `OKcore` and the pure `3 × 3` flip statement `GoodFlip`
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

/-- The admissible Siegel cores: `det = 1`, not `ωI`/`ω²I`, not a transvection. -/
@[expose] def OKcore (a : Matrix (Fin 3) (Fin 3) K) : Prop :=
  a.det = 1 ∧ (∀ μ : K, μ ≠ 1 → μ ^ 3 = 1 → a ≠ μ • (1 : Matrix (Fin 3) (Fin 3) K)) ∧
    ((a - 1) * (a - 1) = 0 → a = 1)

/-- The pure `3 × 3` flip statement. -/
@[expose] def GoodFlip (σ : K →+* K) : Prop :=
  ∀ {S a : Matrix (Fin 3) (Fin 3) K}, HermM σ S → S ≠ 0 → a.det = 1 →
    ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧ OKcore ((1 + T * S) * a)

theorem isUnit_of_det_one {a : Matrix (Fin 3) (Fin 3) K} (h : a.det = 1) : IsUnit a :=
  (Matrix.isUnit_iff_isUnit_det a).2 (by rw [h]; exact isUnit_one)

theorem adjN_sub' {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    adjN σ (A - B) = adjN σ A - adjN σ B := by
  ext i j; simp [adjN]

theorem adjN_smul_one {n : ℕ} (μ : K) :
    adjN σ (μ • (1 : Matrix (Fin n) (Fin n) K)) = σ μ • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [adjN, Matrix.one_apply]
  · have hji : ¬ j = i := fun h => hij h.symm
    simp [adjN, Matrix.one_apply, hij, hji]

theorem adjN_adjN' {n : ℕ} (hσσ : ∀ x, σ (σ x) = x) (A : Matrix (Fin n) (Fin n) K) :
    adjN σ (adjN σ A) = A := by
  ext i j; simp [adjN, hσσ]

/-- `OKcore` is stable under the `σ`-adjoint. -/
theorem OKcore.adj (hσσ : ∀ x, σ (σ x) = x) {a : Matrix (Fin 3) (Fin 3) K} (h : OKcore a) :
    OKcore (adjN σ a) := by
  obtain ⟨hd, hsc, htr⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [det_adjN, hd, map_one]
  · intro μ hμ1 hμ3 heq
    apply hsc (σ μ) (fun h => hμ1 (by simpa [hσσ] using congrArg σ h))
      (by rw [← map_pow, hμ3, map_one])
    have := congrArg (adjN σ) heq
    rw [adjN_adjN' hσσ, adjN_smul_one] at this
    exact this
  · intro hsq
    have h0 := congrArg (adjN σ) hsq
    rw [adjN_mul, adjN_sub', adjN_adjN' hσσ, adjN_one, adjN_zero] at h0
    have := htr h0
    rw [this, adjN_one]

end CFSG.LeanEval.Ore.SUn
