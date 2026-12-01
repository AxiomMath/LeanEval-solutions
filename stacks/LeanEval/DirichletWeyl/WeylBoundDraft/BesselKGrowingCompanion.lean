module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptoticJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReductionOrderCompanion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKGrowingCompanion
open Complex Filter BesselKSpatialJets
open scoped Topology

def potential (ν : ℂ) (a y : ℝ) : ℂ := (a : ℂ)^2+(ν^2-1/4)/(y : ℂ)^2
def growing (ν : ℂ) (a Y y : ℝ) : ℂ := ReductionOrderCompanion.companion (radial ν a) Y y
def growing1 (ν : ℂ) (a Y y : ℝ) : ℂ := ReductionOrderCompanion.companion1 (radial ν a) (radial1 ν a) Y y

lemma exists_nonzero_tail (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y → radial ν a y ≠ 0 := by
  have hp : (0 : ℝ) < Real.sqrt (Real.pi/2)/Real.sqrt a := by positivity
  have hn : ((Real.sqrt (Real.pi/2)/Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he := (BesselKLargeAsymptotic.tendsto_exp_mul_radial ν ha).eventually (eventually_ne_nhds hn)
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  refine ⟨max 1 T,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun y hy => ?_⟩
  exact (mul_ne_zero_iff.mp (hT y ((le_max_right _ _).trans hy))).2

lemma radial2_eq_potential (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    radial2 ν a y = potential ν a y*radial ν a y := by
  have he := radial_equation ν ha hy
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  dsimp [potential]
  field_simp
  linear_combination 4*he

lemma hasDerivAt_growing (ν : ℂ) {a Y y : ℝ} (ha : 0 < a) (hY : 0 < Y)
    (hn : ∀ u : ℝ, Y ≤ u → radial ν a u ≠ 0) (hy : Y < y) :
    HasDerivAt (growing ν a Y) (growing1 ν a Y y) y :=
  ReductionOrderCompanion.hasDerivAt_companion
    (fun _ hu => hasDerivAt_radial ν ha (hY.trans_le hu)) hn hy

lemma hasDerivAt_growing1 (ν : ℂ) {a Y y : ℝ} (ha : 0 < a) (hY : 0 < Y)
    (hn : ∀ u : ℝ, Y ≤ u → radial ν a u ≠ 0) (hy : Y < y) :
    HasDerivAt (growing1 ν a Y) (potential ν a y*growing ν a Y y) y := by
  apply ReductionOrderCompanion.hasDerivAt_companion1
    (fun _ hu => hasDerivAt_radial ν ha (hY.trans_le hu)) _ hn hy
  intro u hu
  simpa only [radial2_eq_potential ν ha (hY.trans hu)] using hasDerivAt_radial1 ν ha (hY.trans hu)

lemma wronskian (ν : ℂ) {a Y y : ℝ} (hn : radial ν a y ≠ 0) :
    radial ν a y*growing1 ν a Y y-radial1 ν a y*growing ν a Y y=1 :=
  ReductionOrderCompanion.wronskian hn

/-- The growing-first Wronskian convention used in the fundamental-pair representation. -/
lemma growing_wronskian (ν : ℂ) {a Y y : ℝ} (hn : radial ν a y ≠ 0) :
    growing1 ν a Y y*radial ν a y-growing ν a Y y*radial1 ν a y=1 := by
  simpa only [mul_comm] using wronskian (Y := Y) ν hn

end DirichletWeylBound.BesselKGrowingCompanion
