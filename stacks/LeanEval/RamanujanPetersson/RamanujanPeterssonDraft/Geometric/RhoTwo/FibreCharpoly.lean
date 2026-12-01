module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.CurveCharpoly
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.FibrePoints
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.FibreDim

set_option maxSynthPendingDepth 3

/-!
# Node R2-FIBCP: `charpoly(F_y^{N/deg y} | H¹(E_ȳ)) = X² - a_t X + p^N`

R2-WEIL for `X = E_y`, `k = κ(y)` (`#κ(y) = p^d`, R2-FIB0), `E = F_{p^N}` with the algebra of
R2-FIBPTS (`m = N/d`, `(p^d)^m = p^N`), `dim H¹ = 2` (R2-DIM), and the point count of R2-FIBPTS;
`traceFrob (ofJ t) = p^N + 1 - #(ofJ t)(F_{p^N})` (`Defs.lean`, `GaloisField.card`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Node R2-FIBCP.** -/
theorem charpoly_jFibFrob_pow [Fact (ℓ ≠ p)] {N : ℕ} (hN : 1 ≤ N) (t : JPoint (p := p) N) :
    (jFibFrob ℓ (jLineClosed t) ^ (N / residueDegree (jLineHom p) (jLinePt t))).charpoly =
      Polynomial.X ^ 2 - C (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) * Polynomial.X +
        C ((p : ℚ_[ℓ]) ^ N) := by
  obtain ⟨inst, hrank, hdiv, hpts⟩ := exists_algebra_jFib_points hN t
  letI := inst
  set d := residueDegree (jLineHom p) (jLinePt t) with hd
  haveI : FiniteDimensional (jRes (jLineClosed t)) (GaloisField p N) := Module.Finite.of_finite
  have hℓ : ℓ ≠ ringChar (jRes (jLineClosed t)) := by
    rw [ringChar.eq (jRes (jLineClosed t)) p]; exact Fact.out
  have h := charpoly_pow_frobenius_one_of_curve (jLineSite p) (jFibObj (jLineClosed t)) (jFibHom (jLineClosed t)) ℓ hℓ p d
    (card_jRes (jLineClosed t)) (finrank_jFibH1 ℓ (jLineClosed t)) (GaloisField p N)
  have hcardGF : Fintype.card (GaloisField p N) = p ^ N := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p N (by omega)
  have hpow : Fintype.card (jRes (jLineClosed t)) ^ (N / d) = p ^ N := by
    rw [card_jRes (jLineClosed t), ← pow_mul]
    exact congrArg _ hdiv
  rw [hrank, hpow, hpts] at h
  have hc : ((Fintype.card (jRes (jLineClosed t)) : ℚ_[ℓ])) ^ (N / d) = (p : ℚ_[ℓ]) ^ N := by
    rw [← Nat.cast_pow, hpow]; push_cast; rfl
  have htf : (((1 + p ^ N : ℕ) : ℚ_[ℓ]) - (Nat.card (WeierstrassCurve.ofJ t.1).toAffine.Point : ℚ_[ℓ])) =
      (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) := by
    simp only [traceFrob, hcardGF]
    push_cast
    ring
  rw [hc, htf] at h
  exact h
