module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductMultilinearBound
variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A literal pure-coordinate sector of a multilinear map on a product. -/
def sector {n : ℕ} (L : (E × P) [×n]→L[ℝ] G) (s : Finset (Fin n)) :
    (E × P) [×n]→L[ℝ] G :=
  L.compContinuousLinearMap (fun i => if i ∈ s then
    (ContinuousLinearMap.inl ℝ E P).comp (ContinuousLinearMap.fst ℝ E P) else
    (ContinuousLinearMap.inr ℝ E P).comp (ContinuousLinearMap.snd ℝ E P))

lemma sector_apply {n : ℕ} (L : (E × P) [×n]→L[ℝ] G)
    (s : Finset (Fin n)) (v : Fin n → E × P) :
    sector L s v = L (s.piecewise (fun i => ((v i).1,0)) (fun i => (0,(v i).2))) := by
  simp only [sector,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  by_cases h : i ∈ s <;> simp [Finset.piecewise,h]

/-- Expanding each product-space vector into its two coordinates gives all sectors. -/
lemma sum_sector {n : ℕ} (L : (E × P) [×n]→L[ℝ] G) (v : Fin n → E × P) :
    L v = ∑ s : Finset (Fin n), sector L s v := by
  have he : v = (fun i => ((v i).1,0)) + (fun i => (0,(v i).2)) := by ext i <;> simp
  conv_lhs => rw [he]
  exact (L.toMultilinearMap.map_add_univ _ _).trans
    (Finset.sum_congr rfl (fun s _ => (sector_apply L s v).symm))

/-- No dimension-dependent constant is needed: all pure sectors bounded by B
control the original operator norm by 2^n B. Symmetry is not required here. -/
theorem norm_le {n : ℕ} (L : (E × P) [×n]→L[ℝ] G) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ s : Finset (Fin n), ‖sector L s‖ ≤ B) :
    ‖L‖ ≤ 2^n * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [sum_sector L v]
  calc
    _ ≤ ∑ s : Finset (Fin n), ‖sector L s v‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Finset (Fin n), B * ∏ i, ‖v i‖ :=
      Finset.sum_le_sum (fun s _ => ((sector L s).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (h s) (Finset.prod_nonneg (fun i _ => norm_nonneg _))))
    _ = _ := by simp [mul_assoc]

end DirichletWeylBound.ProductMultilinearBound
