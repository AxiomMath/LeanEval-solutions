module
public import Mathlib.Analysis.Normed.Module.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactRestrictionCriterion
import Mathlib.Algebra.Order.Algebra

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.QuadraticRestrictionCompactness
open scoped ENNReal
/-- Explicit local tolerance for a quadratic mass bound. -/
theorem quadratic_tolerance {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x < δ → y < δ →
      C * (x ^ 2 + y ^ 2) ≤ ε ^ 2 / 4 := by
  let δ := min 1 (ε ^ 2 / (8 * (C+1)))
  have hp : 0 < 8 * (C+1) := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (sq_pos_of_pos hε) hp)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : 8 * (C+1) * δ ≤ ε ^ 2 := by
    have hh : δ * (8 * (C+1)) ≤ ε ^ 2 := (le_div_iff₀ hp).mp (min_le_right _ _)
    nlinarith
  refine ⟨δ,hδ,fun x y hx hy hxd hyd => ?_⟩
  have hx1 : x ≤ 1 := hxd.le.trans hδ1
  have hy1 : y ≤ 1 := hyd.le.trans hδ1
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hcxy : C * (x ^ 2 + y ^ 2) ≤ C * (2*δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  nlinarith

variable {H E A B ι : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem control (I : H →+ E) (a : H →L[ℝ] A) (b : H →L[ℝ] B)
    (τ : H → ENNReal) {C R ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hmass : ∀ u : H, ENNReal.ofReal (‖I u‖ ^ 2) ≤
      ENNReal.ofReal (C * (‖a u‖ ^ 2 + ‖b u‖ ^ 2)) + τ u)
    (htail : ∀ u : H, ‖u‖ ≤ 2*R → τ u < ENNReal.ofReal (ε ^ 2 / 2)) :
    ∃ δ > (0:ℝ), ∀ u ∈ Metric.closedBall (0 : H) R,
      ∀ v ∈ Metric.closedBall (0 : H) R,
      dist (a u,b u) (a v,b v) < δ → dist (I u) (I v) < ε := by
  obtain ⟨δ,hδ,hquad⟩ := quadratic_tolerance (C := C) (ε := ε) hC hε
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv hdist
  have huR : ‖u‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  have hvR : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have huvR : ‖u-v‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith)
  have hd : dist (a u) (a v) < δ ∧
      dist (b u) (b v) < δ := by
    simpa only [Prod.dist_eq,max_lt_iff] using hdist
  have haδ : ‖a (u-v)‖ < δ := by simpa only [map_sub,dist_eq_norm] using hd.1
  have hbδ : ‖b (u-v)‖ < δ := by simpa only [map_sub,dist_eq_norm] using hd.2
  have hm := hmass (u-v)
  have hsmall := hquad _ _ (norm_nonneg _) (norm_nonneg _) haδ hbδ
  have hall : ENNReal.ofReal (‖I (u-v)‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    apply hm.trans_lt
    calc
      _ ≤ ENNReal.ofReal (ε ^ 2 / 4) + τ (u-v) :=
        add_le_add (ENNReal.ofReal_le_ofReal hsmall) le_rfl
      _ < ENNReal.ofReal (ε ^ 2 / 4) + ENNReal.ofReal (ε ^ 2 / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (htail (u-v) huvR)
      _ < ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr (by nlinarith)
  have hs : ‖I (u-v)‖ ^ 2 < ε ^ 2 := (ENNReal.ofReal_lt_ofReal_iff
    (sq_pos_of_pos hε)).mp hall
  rw [dist_eq_norm,← map_sub]
  nlinarith [norm_nonneg (I (u-v))]

/-- A generic finite-net form of Rellich exhaustion with explicit quadratic tail errors. -/
theorem totallyBounded_image (I : H →+ E) (a : ι → H →L[ℝ] A) (b : ι → H →L[ℝ] B)
    (C : ι → ℝ) (τ : ι → H → ENNReal) (hC : ∀ i, 0 ≤ C i)
    (hmass : ∀ i u, ENNReal.ofReal (‖I u‖ ^ 2) ≤
      ENNReal.ofReal (C i * (‖a i u‖ ^ 2 + ‖b i u‖ ^ 2)) + τ i u)
    (htail : ∀ R : ℝ, 0 ≤ R → ∀ δ > (0:ℝ), ∃ i : ι,
      ∀ u : H, ‖u‖ ≤ R → τ i u < ENNReal.ofReal δ)
    (hlocal : ∀ i R, TotallyBounded ((fun u => (a i u,b i u)) '' Metric.closedBall 0 R))
    {R : ℝ} (hR : 0 ≤ R) : TotallyBounded (I '' Metric.closedBall 0 R) := by
  apply CompactRestrictionCriterion.totallyBounded_image _ _ (fun i u => (a i u,b i u))
  · exact fun i => hlocal i R
  · intro ε hε
    obtain ⟨i,hi⟩ := htail (2*R) (by positivity) (ε ^ 2 / 2) (by positivity)
    obtain ⟨δ,hδ,hd⟩ := control I (a i) (b i) (τ i) (hC i) hε (hmass i) hi
    exact ⟨i,δ,hδ,hd⟩

end DirichletWeylBound.QuadraticRestrictionCompactness
