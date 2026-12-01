module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DiagonalWeightSum

open Complex

/-- Positive integer indices, represented without zero terms. -/
def index (n : ℕ) : ℝ := (n : ℝ) + 1

theorem index_pos (n : ℕ) : 0 < index n := by unfold index; positivity

/-- The actual absolute diagonal summand, with d,n₂,n₃ all positive. -/
noncomputable def term {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (p : ℕ × ℕ × ℕ) : ℝ :=
  (index p.1 * index p.2.1 * index p.2.2)⁻¹ *
    ‖GL2AFEWeight.weight χ 1 t (index p.2.1 * index p.2.2 / (q : ℝ))‖ *
      ‖GL2AFEWeight.weight χ 2 t
        (index p.2.1 * index p.2.2 * index p.1 ^ 2 / (q : ℝ) ^ 2)‖

noncomputable def diagonalSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ × ℕ, term χ t p

noncomputable def pFactor (δ : ℝ) (n : ℕ) : ℝ := index n ^ (-1 - 2 * δ)

noncomputable def tripleFactor (δ : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  pFactor δ p.1 * (pFactor δ p.2.1 * pFactor δ p.2.2)

theorem pFactor_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ pFactor δ n :=
  Real.rpow_nonneg (index_pos n).le _

theorem tripleFactor_nonneg (δ : ℝ) (p : ℕ × ℕ × ℕ) : 0 ≤ tripleFactor δ p :=
  mul_nonneg (pFactor_nonneg _ _) (mul_nonneg (pFactor_nonneg _ _) (pFactor_nonneg _ _))

theorem term_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ × ℕ × ℕ) :
    0 ≤ term χ t p := by
  unfold term
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg (index_pos _).le (index_pos _).le) (index_pos _).le)) (norm_nonneg _)) (norm_nonneg _)

theorem summable_pFactor {δ : ℝ} (hδ : 0 < δ) : Summable (pFactor δ) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - 2 * δ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  change Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-1 - 2 * δ))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem summable_tripleFactor {δ : ℝ} (hδ : 0 < δ) : Summable (tripleFactor δ) := by
  have h := summable_pFactor hδ
  exact h.mul_of_nonneg (h.mul_of_nonneg h (pFactor_nonneg δ) (pFactor_nonneg δ))
    (pFactor_nonneg δ) (fun p => mul_nonneg (pFactor_nonneg _ _) (pFactor_nonneg _ _))

/-- Real-power bookkeeping preserves precisely q^(3δ), with the same convergent exponent in all indices. -/
theorem power_factorization {d n r Q : ℝ} (hd : 0 < d) (hn : 0 < n) (hr : 0 < r)
    (hQ : 0 < Q) (δ : ℝ) :
    (d * n * r)⁻¹ * ((n * r) / Q) ^ (-δ) * ((n * r * d ^ 2) / Q ^ 2) ^ (-δ) =
      Q ^ (3 * δ) * (d ^ (-1 - 2 * δ) * (n ^ (-1 - 2 * δ) * r ^ (-1 - 2 * δ))) := by
  have hdiv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (a / b) ^ (-δ) = a ^ (-δ) * b ^ δ := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul]
  have hs (a : ℝ) (ha : 0 < a) (x : ℝ) : (a ^ 2) ^ x = a ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  rw [hdiv (n * r) Q (mul_pos hn hr) hQ,
    hdiv (n * r * d ^ 2) (Q ^ 2) (by positivity) (by positivity),
    Real.mul_rpow (mul_nonneg hn.le hr.le) (sq_nonneg d),
    Real.mul_rpow hn.le hr.le, hs d hd, hs Q hQ]
  have hdp : d ^ (-1 - 2 * δ) = d⁻¹ * d ^ (2 * -δ) := by
    rw [show -1 - 2 * δ = (-1 : ℝ) + 2 * -δ by ring, Real.rpow_add hd, Real.rpow_neg_one]
  have hnp (a : ℝ) (ha : 0 < a) :
      a ^ (-1 - 2 * δ) = a⁻¹ * (a ^ (-δ) * a ^ (-δ)) := by
    rw [← Real.rpow_add ha, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 1
    ring
  have hq : Q ^ (3 * δ) = Q ^ δ * Q ^ (2 * δ) := by
    rw [← Real.rpow_add hQ]
    congr 1
    ring
  rw [hdp, hnp n hn, hnp r hr, hq, mul_inv_rev, mul_inv_rev]
  ring

/-- Both genuine GL2 small-line estimates give a joint summable majorant. -/
theorem exists_term_majorant (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (p : ℕ × ℕ × ℕ),
      term χ t p ≤ C * (q : ℝ) ^ (3 * δ) * (1 + |t|) ^ (3 * δ) * tripleFactor δ p := by
  obtain ⟨A, hA, h₁⟩ := GL2AFEWeight.exists_weight_small_line 1 (by norm_num) δ hδ hδ'
  obtain ⟨B, hB, h₂⟩ := GL2AFEWeight.exists_weight_small_line 2 (by norm_num) δ hδ hδ'
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro q inst χ t p
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd := index_pos p.1
  have hn := index_pos p.2.1
  have hr := index_pos p.2.2
  have ha := h₁ q χ t (index p.2.1 * index p.2.2 / (q : ℝ)) (by positivity)
  have hb := h₂ q χ t (index p.2.1 * index p.2.2 * index p.1 ^ 2 / (q : ℝ) ^ 2) (by positivity)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at ha hb
  have hH : (1 + |t|) ^ δ * (1 + |t|) ^ (2 * δ) = (1 + |t|) ^ (3 * δ) := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + |t|)]
    congr 1
    ring
  unfold term
  calc
    _ ≤ (index p.1 * index p.2.1 * index p.2.2)⁻¹ *
        (A * (1 + |t|) ^ δ * (index p.2.1 * index p.2.2 / (q : ℝ)) ^ (-δ)) *
        (B * (1 + |t|) ^ (2 * δ) *
          (index p.2.1 * index p.2.2 * index p.1 ^ 2 / (q : ℝ) ^ 2) ^ (-δ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (norm_nonneg _) (by positivity)
    _ = (A * B) * ((1 + |t|) ^ δ * (1 + |t|) ^ (2 * δ)) *
        ((index p.1 * index p.2.1 * index p.2.2)⁻¹ *
          (index p.2.1 * index p.2.2 / (q : ℝ)) ^ (-δ) *
          (index p.2.1 * index p.2.2 * index p.1 ^ 2 / (q : ℝ) ^ 2) ^ (-δ)) := by ring
    _ = _ := by rw [hH, power_factorization hd hn hr hq]; unfold tripleFactor pFactor; ring

/-- The actual diagonal series is jointly summable, not merely iterated summable. -/
theorem summable_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (term χ t) := by
  obtain ⟨C, hC, hbound⟩ := exists_term_majorant (1 / 2) (by norm_num) (by norm_num)
  have hs := (summable_tripleFactor (δ := 1 / 2) (by norm_num)).mul_left
    (C * (q : ℝ) ^ (3 * (1 / 2 : ℝ)) * (1 + |t|) ^ (3 * (1 / 2 : ℝ)))
  exact Summable.of_nonneg_of_le (term_nonneg χ t) (hbound q χ t) hs

/-- The total absolute diagonal weight has an arbitrary subpower bound, uniformly in q,χ,t. -/
theorem exists_diagonalSum_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      diagonalSum χ t ≤ C * ((q : ℝ) * (1 + |t|)) ^ η := by
  let δ : ℝ := min (η / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have hδη : 3 * δ ≤ η := by have := min_le_left (η / 3) (1 / 2); dsimp [δ]; linarith
  obtain ⟨A, hA, hbound⟩ := exists_term_majorant δ hδ hδ'
  let P : ℝ := ∑' p : ℕ × ℕ × ℕ, tripleFactor δ p
  refine ⟨A * (|P| + 1), mul_pos hA (by positivity), ?_⟩
  intro q inst χ t
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hH : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hQ : (1 : ℝ) ≤ (q : ℝ) * (1 + |t|) := by nlinarith
  have he : ((q : ℝ) * (1 + |t|)) ^ (3 * δ) ≤ ((q : ℝ) * (1 + |t|)) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hQ hδη
  have hP : P ≤ |P| + 1 := by linarith [le_abs_self P]
  calc
    diagonalSum χ t ≤ ∑' p : ℕ × ℕ × ℕ,
        (A * (q : ℝ) ^ (3 * δ) * (1 + |t|) ^ (3 * δ)) * tripleFactor δ p :=
      (summable_term χ t).tsum_le_tsum (hbound q χ t)
        ((summable_tripleFactor hδ).mul_left _)
    _ = (A * ((q : ℝ) * (1 + |t|)) ^ (3 * δ)) * P := by
      rw [tsum_mul_left, Real.mul_rpow (by positivity : (0 : ℝ) ≤ q) (by positivity)]
      dsimp [P]
      ring
    _ ≤ (A * ((q : ℝ) * (1 + |t|)) ^ (3 * δ)) * (|P| + 1) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (A * ((q : ℝ) * (1 + |t|)) ^ η) * (|P| + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA.le) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.DiagonalWeightSum
