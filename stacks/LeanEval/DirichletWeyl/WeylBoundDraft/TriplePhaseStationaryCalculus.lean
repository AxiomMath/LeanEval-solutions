module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryMap
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseStationaryCalculus
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryMap

lemma continuous_side1 (a : Fin 3 → ℝ) : Continuous (side1 a) := by unfold side1;fun_prop
lemma continuous_side2 (a : Fin 3 → ℝ) : Continuous (side2 a) := by unfold side2;fun_prop
lemma continuous_root0 (a : Fin 3 → ℝ) : Continuous (root0 a) := by unfold root0 side1 side2;fun_prop
lemma continuous_inverse (a : Fin 3 → ℝ) : Continuous (inverse a) := by
  unfold inverse
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_root0 a).pow 2
  · exact continuous_side1 a
  · exact continuous_side2 a
lemma continuous_chart (a : Fin 3 → ℝ) : Continuous (chart a) := by
  unfold chart
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [chart] <;> fun_prop

lemma isOpen_target (a : Fin 3 → ℝ) : IsOpen (target a) :=
  (isOpen_lt continuous_const (continuous_side1 a)).inter
    ((isOpen_lt continuous_const (continuous_side2 a)).inter
      (isOpen_lt continuous_const (continuous_root0 a)))

lemma isOpen_positive : IsOpen (positive : Set Vector) := by
  change IsOpen {x : Vector | ∀ i, 0<x i}
  simpa only [Set.ofPred_forall] using (isOpen_iInter_of_finite fun i : Fin 3 =>
    isOpen_lt continuous_const (show Continuous (fun x : Vector => x i) by fun_prop))

/-- A concrete homeomorphism between the positive orthant and its exact open chart image. -/
def homeomorph {a : Fin 3 → ℝ} (ha : 0<a 0) : OpenPartialHomeomorph Vector Vector where
  toFun := chart a
  invFun := inverse a
  source := positive
  target := TriplePhaseStationaryMap.target a
  map_source' := fun _ hx => chart_mem_target ha hx
  map_target' := fun _ hz => inverse_positive hz
  left_inv' := fun _ hx => inverse_chart ha hx
  right_inv' := fun _ hz => chart_inverse ha hz
  continuousOn_toFun := (continuous_chart a).continuousOn
  continuousOn_invFun := (continuous_inverse a).continuousOn
  open_source := isOpen_positive
  open_target := isOpen_target a

lemma contDiff_side1 (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (side1 a) := by unfold side1;fun_prop
lemma contDiff_side2 (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (side2 a) := by unfold side2;fun_prop

lemma contDiffAt_root0 (a : Fin 3 → ℝ) {z : Vector} (hz : z ∈ target a) : ContDiffAt ℝ ∞ (root0 a) z := by
  have hp : ContDiffAt ℝ ∞ (fun v : Vector => v 0) z := contDiffAt_piLp_apply 2
  have hs := ((contDiff_side1 a).contDiffAt.mul (contDiff_side2 a).contDiffAt).sqrt
    (mul_pos hz.1 hz.2.1).ne'
  exact (hp.div_const (Real.sqrt (a 0))).add (hs.div_const (a 0))

lemma contDiffAt_inverse (a : Fin 3 → ℝ) {z : Vector} (hz : z ∈ target a) : ContDiffAt ℝ ∞ (inverse a) z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiffAt_root0 a hz).pow 2
  · exact (contDiff_side1 a).contDiffAt
  · exact (contDiff_side2 a).contDiffAt

lemma contDiffAt_chart (a : Fin 3 → ℝ) {x : Vector} (hx : x ∈ positive) : ContDiffAt ℝ ∞ (chart a) x := by
  have hcoord (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Vector => y i) x := contDiffAt_piLp_apply 2
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun y : Vector => Real.sqrt (a 0)*Real.sqrt (y 0)-Real.sqrt (y 1*y 2)/Real.sqrt (a 0)) x
    have hs := ((hcoord 1).mul (hcoord 2)).sqrt (mul_pos (hx 1) (hx 2)).ne'
    exact (contDiffAt_const.mul ((hcoord 0).sqrt (hx 0).ne')).sub
      (hs.div_const (Real.sqrt (a 0)))
  · dsimp [chart]
    fun_prop
  · dsimp [chart]
    fun_prop

lemma root0_zero {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) : root0 a 0=Real.sqrt (a 1*a 2) := by
  have he : side1 a 0*side2 a 0=(a 0)^2*(a 1*a 2) := by simp [side1,side2];ring
  rw [root0,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (ha 0).le]
  simp only [PiLp.zero_apply,zero_div,zero_add]
  field_simp [(ha 0).ne']

lemma zero_mem_target {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) : (0 : Vector) ∈ target a := by
  refine ⟨?_,?_,?_⟩
  · simpa [side1] using mul_pos (ha 0) (ha 2)
  · simpa [side2] using mul_pos (ha 0) (ha 1)
  · rw [root0_zero ha]
    exact Real.sqrt_pos.mpr (mul_pos (ha 1) (ha 2))

lemma inverse_zero {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) : inverse a 0=criticalPoint a := by
  ext i
  fin_cases i
  · change (root0 a 0)^2=a 1*a 2
    rw [root0_zero ha,Real.sq_sqrt (mul_pos (ha 1) (ha 2)).le]
  · simp [inverse,criticalPoint,side1]
  · simp [inverse,criticalPoint,side2]

lemma chart_criticalPoint {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) : chart a (criticalPoint a)=0 := by
  rw [← inverse_zero ha,chart_inverse (ha 0) (zero_mem_target ha)]

end DirichletWeylBound.TriplePhaseStationaryCalculus
