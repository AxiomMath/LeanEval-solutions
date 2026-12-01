module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseHessian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set Real
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseStationaryMap
open ProductMellin TriplePhaseGeometry

/-- The two affine inverse coordinates of the exact quadratic chart. -/
def side1 (a : Fin 3 → ℝ) (z : Vector) : ℝ := a 0*a 2+Real.sqrt (a 0)*(z 1+z 2)
def side2 (a : Fin 3 → ℝ) (z : Vector) : ℝ := a 0*a 1+Real.sqrt (a 0)*(z 1-z 2)
def root0 (a : Fin 3 → ℝ) (z : Vector) : ℝ :=
  z 0/Real.sqrt (a 0)+Real.sqrt (side1 a z*side2 a z)/a 0

def inverse (a : Fin 3 → ℝ) (z : Vector) : Vector :=
  WithLp.toLp 2 ![(root0 a z)^2,side1 a z,side2 a z]

def chart (a : Fin 3 → ℝ) (x : Vector) : Vector := WithLp.toLp 2 ![
  Real.sqrt (a 0)*Real.sqrt (x 0)-Real.sqrt (x 1*x 2)/Real.sqrt (a 0),
  (x 1-a 0*a 2+(x 2-a 0*a 1))/(2*Real.sqrt (a 0)),
  (x 1-a 0*a 2-(x 2-a 0*a 1))/(2*Real.sqrt (a 0))]

/-- Exact image of the positive orthant under the quadratic chart. -/
def target (a : Fin 3 → ℝ) : Set Vector :=
  {z | 0<side1 a z ∧ 0<side2 a z ∧ 0<root0 a z}

def quadratic (s : ℝ) (z : Vector) : ℝ := s*(-(z 0)^2+(z 1)^2-(z 2)^2)

lemma side1_chart {a : Fin 3 → ℝ} (ha : 0<a 0) (x : Vector) : side1 a (chart a x)=x 1 := by
  dsimp [side1,chart]
  field_simp [(Real.sqrt_pos.mpr ha).ne']
  ring

lemma side2_chart {a : Fin 3 → ℝ} (ha : 0<a 0) (x : Vector) : side2 a (chart a x)=x 2 := by
  dsimp [side2,chart]
  field_simp [(Real.sqrt_pos.mpr ha).ne']
  ring

lemma root0_chart {a : Fin 3 → ℝ} (ha : 0<a 0) (x : Vector) :
    root0 a (chart a x)=Real.sqrt (x 0) := by
  rw [root0,side1_chart ha,side2_chart ha]
  dsimp [chart]
  field_simp [(Real.sqrt_pos.mpr ha).ne',ha.ne']
  rw [Real.sq_sqrt ha.le]
  ring

lemma chart_mem_target {a : Fin 3 → ℝ} (ha : 0<a 0) {x : Vector} (hx : x ∈ positive) :
    chart a x ∈ target a := by
  exact ⟨by rw [side1_chart ha];exact hx 1,by rw [side2_chart ha];exact hx 2,
    by rw [root0_chart ha];exact Real.sqrt_pos.mpr (hx 0)⟩

lemma inverse_chart {a : Fin 3 → ℝ} (ha : 0<a 0) {x : Vector} (hx : x ∈ positive) :
    inverse a (chart a x)=x := by
  ext i
  fin_cases i
  · change (root0 a (chart a x))^2=x 0
    rw [root0_chart ha,Real.sq_sqrt (hx 0).le]
  · exact side1_chart ha x
  · exact side2_chart ha x

lemma inverse_positive {a : Fin 3 → ℝ} {z : Vector} (hz : z ∈ target a) : inverse a z ∈ positive := by
  intro i
  fin_cases i
  · exact sq_pos_of_pos hz.2.2
  · exact hz.1
  · exact hz.2.1

lemma chart_inverse {a : Fin 3 → ℝ} (ha : 0<a 0) {z : Vector} (hz : z ∈ target a) :
    chart a (inverse a z)=z := by
  ext i
  fin_cases i
  · change Real.sqrt (a 0)*Real.sqrt ((root0 a z)^2)-
      Real.sqrt (side1 a z*side2 a z)/Real.sqrt (a 0)=z 0
    rw [Real.sqrt_sq hz.2.2.le]
    unfold root0
    field_simp [(Real.sqrt_pos.mpr ha).ne',ha.ne']
    linear_combination Real.sqrt (side1 a z*side2 a z)*(Real.sq_sqrt ha.le)
  · dsimp [chart,inverse,side1,side2]
    field_simp [(Real.sqrt_pos.mpr ha).ne']
    ring
  · dsimp [chart,inverse,side1,side2]
    field_simp [(Real.sqrt_pos.mpr ha).ne']
    ring

lemma chart_injOn {a : Fin 3 → ℝ} (ha : 0<a 0) : InjOn (chart a) positive := by
  intro x hx y hy h
  rw [← inverse_chart ha hx,← inverse_chart ha hy,h]

lemma inverse_injOn {a : Fin 3 → ℝ} (ha : 0<a 0) : InjOn (inverse a) (target a) := by
  intro x hx y hy h
  rw [← chart_inverse ha hx,← chart_inverse ha hy,h]

lemma inverse_image {a : Fin 3 → ℝ} (ha : 0<a 0) : inverse a '' target a=positive := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact inverse_positive hz
  · intro hx
    exact ⟨chart a x,chart_mem_target ha hx,inverse_chart ha hx⟩

lemma height_split {x : Vector} (hx : x ∈ positive) :
    height x=Real.sqrt (x 0)*Real.sqrt (x 1*x 2) := by
  unfold height
  rw [mul_assoc,Real.sqrt_mul (hx 0).le]

/-- The literal phase is exactly quadratic in the displayed nonlinear coordinates. -/
theorem phase_chart (s : ℝ) {a : Fin 3 → ℝ} (ha : 0<a 0) {x : Vector} (hx : x ∈ positive) :
    phase s (fun i => s*a i) x= -s*(a 0*a 1*a 2)+quadratic s (chart a x) := by
  have h0 := Real.sq_sqrt (hx 0).le
  have h12 := Real.sq_sqrt (mul_pos (hx 1) (hx 2)).le
  have ha0 := Real.sq_sqrt ha.le
  rw [phase,height_split hx]
  simp only [Fin.sum_univ_three]
  dsimp [quadratic,chart]
  field_simp [(Real.sqrt_pos.mpr ha).ne']
  simp only [ha0]
  linear_combination 4*s*(a 0)^2*h0+4*s*h12

/-- The actual positive inverse chart puts the phase into its signed diagonal normal form. -/
theorem phase_inverse (s : ℝ) {a : Fin 3 → ℝ} (ha : 0<a 0) {z : Vector} (hz : z ∈ target a) :
    phase s (fun i => s*a i) (inverse a z)= -s*(a 0*a 1*a 2)+quadratic s z := by
  rw [phase_chart s ha (inverse_positive hz),chart_inverse ha hz]

end DirichletWeylBound.TriplePhaseStationaryMap
