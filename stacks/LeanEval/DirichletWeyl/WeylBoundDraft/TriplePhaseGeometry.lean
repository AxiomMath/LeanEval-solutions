module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TriplePhaseGeometry
open Real Set ProductMellin
open scoped ContDiff

abbrev Vector := Space 3

def height (x : Vector) : ℝ := Real.sqrt (x 0*x 1*x 2)

def phase (s : ℝ) (m : Fin 3 → ℝ) (x : Vector) : ℝ := 2*s*height x-∑ i, m i*x i

def gradient (s : ℝ) (m : Fin 3 → ℝ) (x : Vector) (i : Fin 3) : ℝ := s*height x/x i-m i

def criticalPoint (m : Fin 3 → ℝ) : Vector := WithLp.toLp 2 ![m 1*m 2,m 0*m 2,m 0*m 1]

lemma height_pos {x : Vector} (hx : x ∈ positive) : 0 < height x :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2))

lemma height_sq {x : Vector} (hx : x ∈ positive) : (height x)^2=x 0*x 1*x 2 :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (hx 0).le (hx 1).le) (hx 2).le)

lemma sign_ne_zero {s : ℝ} (hs : s^2=1) : s ≠ 0 := by intro h; simp [h] at hs

def differential (s : ℝ) (m : Fin 3 → ℝ) (x : Vector) : Vector →L[ℝ] ℝ :=
  ∑ i, gradient s m x i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i

/-- The displayed gradient is the genuine Fréchet derivative on the positive orthant. -/
theorem hasFDerivAt_phase (s : ℝ) (m : Fin 3 → ℝ) {x : Vector} (hx : x ∈ positive) :
    HasFDerivAt (phase s m) (differential s m x) x := by
  let p (i : Fin 3) : Vector →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have hp := (((p 0).hasFDerivAt (x := x)).mul ((p 1).hasFDerivAt (x := x))).mul ((p 2).hasFDerivAt (x := x))
  have hl := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((p i).hasFDerivAt (x := x)).const_mul (m i))
  have ht := ((hp.sqrt ((mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)).ne')).const_mul (2*s)).sub hl
  refine HasFDerivAt.congr_fderiv ht ?_
  · ext v
    simp [differential,gradient,p,height,Fin.sum_univ_succ]
    have hsq := height_sq hx
    have hh := (height_pos hx).ne'
    dsimp [height] at hh hsq
    field_simp [hh,(hx 0).ne',(hx 1).ne',(hx 2).ne']
    linear_combination -s*(x 1*x 2*v 0+x 0*x 2*v 1+x 0*x 1*v 2)*hsq

lemma critical_equations {s : ℝ} {m : Fin 3 → ℝ} {x : Vector} (hx : x ∈ positive) :
    (∀ i, gradient s m x i=0) ↔ ∀ i, m i*x i=s*height x := by
  constructor
  · intro h i
    have hi := h i
    dsimp only [gradient] at hi
    exact ((div_eq_iff (hx i).ne').mp (sub_eq_zero.mp hi)).symm
  · intro h i
    dsimp only [gradient]
    apply sub_eq_zero.mpr
    exact (div_eq_iff (hx i).ne').mpr (h i).symm

lemma critical_sign {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ} {x : Vector}
    (hx : x ∈ positive) (hcrit : ∀ i, gradient s m x i=0) : ∀ i, 0<s*m i := by
  intro i
  have he := (critical_equations hx).mp hcrit i
  have hmul : (s*m i)*x i=height x := by linear_combination s*he + height x*hs
  exact (mul_pos_iff_of_pos_right (hx i)).mp (hmul.symm ▸ height_pos hx)

lemma critical_coordinates {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ} {x : Vector}
    (hx : x ∈ positive) (hcrit : ∀ i, gradient s m x i=0) : x=criticalPoint m := by
  have he := (critical_equations hx).mp hcrit
  have hm (i : Fin 3) : m i=s*height x/x i := (eq_div_iff (hx i).ne').mpr (he i)
  have hx0 := (hx 0).ne'; have hx1 := (hx 1).ne'; have hx2 := (hx 2).ne'
  have hsh : (s*height x)^2=x 0*x 1*x 2 := by rw [mul_pow,hs,one_mul,height_sq hx]
  apply PiLp.ext
  intro i
  fin_cases i <;> dsimp [criticalPoint]
  all_goals rw [hm,hm]
  all_goals field_simp
  all_goals nlinarith [hsh]

lemma criticalPoint_positive {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0<s*m i) : criticalPoint m ∈ positive := by
  have hpair (i j : Fin 3) : 0<m i*m j := by
    have he : m i*m j=(s*m i)*(s*m j) := by linear_combination -(m i*m j)*hs
    rw [he]
    exact mul_pos (hm i) (hm j)
  intro i
  fin_cases i <;> exact hpair _ _

lemma height_criticalPoint {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0<s*m i) : height (criticalPoint m)=s*(m 0*m 1*m 2) := by
  have hpos : 0<s*(m 0*m 1*m 2) := by
    have he : s*(m 0*m 1*m 2)=(s*m 0)*(s*m 1)*(s*m 2) := by
      linear_combination -(s*m 0*m 1*m 2)*hs
    rw [he]
    exact mul_pos (mul_pos (hm 0) (hm 1)) (hm 2)
  apply (sq_eq_sq₀ (height_pos (criticalPoint_positive hs hm)).le hpos.le).mp
  rw [height_sq (criticalPoint_positive hs hm)]
  dsimp [criticalPoint]
  linear_combination -(m 0*m 1*m 2)^2*hs

lemma criticalPoint_is_critical {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0<s*m i) : ∀ i, gradient s m (criticalPoint m) i=0 := by
  apply (critical_equations (criticalPoint_positive hs hm)).mpr
  intro i
  rw [height_criticalPoint hs hm]
  fin_cases i <;> dsimp [criticalPoint] <;> linear_combination -(m 0*m 1*m 2)*hs

/-- Exactly one positive critical point exists, precisely when all frequencies have the phase sign. -/
theorem critical_iff {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ} {x : Vector} (hx : x ∈ positive) :
    (∀ i, gradient s m x i=0) ↔ (∀ i, 0<s*m i) ∧ x=criticalPoint m := by
  constructor
  · intro h
    exact ⟨critical_sign hs hx h,critical_coordinates hs hx h⟩
  · rintro ⟨hm,rfl⟩
    exact criticalPoint_is_critical hs hm

/-- The critical phase equals the negative frequency product, fixing the cubic Fourier phase sign. -/
theorem critical_value {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0<s*m i) : phase s m (criticalPoint m)=-(m 0*m 1*m 2) := by
  unfold phase
  rw [height_criticalPoint hs hm]
  norm_num [Fin.sum_univ_succ,criticalPoint]
  linear_combination 2*(m 0*m 1*m 2)*hs

/-- Frequencies of the wrong sign cannot be stationary in that coordinate. -/
theorem forbidden_sign_gradient_lower {s : ℝ} (hs : s^2=1) (m : Fin 3 → ℝ)
    {x : Vector} (hx : x ∈ positive) (i : Fin 3) (hm : s*m i ≤ 0) :
    height x/x i ≤ |gradient s m x i| := by
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have he : s*gradient s m x i=height x/x i-s*m i := by
    unfold gradient
    field_simp [(hx i).ne']
    linear_combination height x*hs
  have hb : height x/x i ≤ s*gradient s m x i := by rw [he]; linarith
  calc
    _ ≤ s*gradient s m x i := hb
    _ ≤ |s*gradient s m x i| := le_abs_self _
    _ = _ := by rw [abs_mul,hsabs,one_mul]

/-- Height varies by only fixed factors on the true anisotropic dyadic box. -/
theorem height_dyadic_bounds (N : Fin 3 → ℝ) (hN : ∀ i, 0<N i) {x : Vector}
    (hx : x ∈ box (fun i => N i/2) (fun i => 2*N i)) :
    Real.sqrt (N 0*N 1*N 2)/4 ≤ height x ∧ height x ≤ 4*Real.sqrt (N 0*N 1*N 2) := by
  have hxpos : x ∈ positive := fun i => (half_pos (hN i)).trans_le (hx i).1
  have hprod : 0<N 0*N 1*N 2 := mul_pos (mul_pos (hN 0) (hN 1)) (hN 2)
  have hsqrt := Real.sq_sqrt hprod.le
  have hsqrtpos := Real.sqrt_pos.mpr hprod
  have hn0 := hN 0; have hn1 := hN 1; have hn2 := hN 2
  have hx0 := hxpos 0; have hx1 := hxpos 1; have hx2 := hxpos 2
  have hlow : N 0/2*(N 1/2)*(N 2/2) ≤ x 0*x 1*x 2 := by
    gcongr <;> exact (hx _).1
  have hupp : x 0*x 1*x 2 ≤ (2*N 0)*(2*N 1)*(2*N 2) := by
    gcongr <;> exact (hx _).2
  constructor <;> nlinarith [height_sq hxpos,height_pos hxpos]

/-- Stationarity forces the frequency scales specified by Annals11.4, with explicit fixed constants. -/
theorem critical_dyadic_localization {s : ℝ} (hs : s^2=1) (m N : Fin 3 → ℝ)
    (hN : ∀ i, 0<N i) {x : Vector} (hx : x ∈ box (fun i => N i/2) (fun i => 2*N i))
    (hcrit : ∀ i, gradient s m x i=0) (i : Fin 3) :
    Real.sqrt (N 0*N 1*N 2)/8 ≤ |m i| * N i ∧ |m i| * N i ≤ 8*Real.sqrt (N 0*N 1*N 2) := by
  have hxpos : x ∈ positive := fun i => (half_pos (hN i)).trans_le (hx i).1
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have he := congrArg abs ((critical_equations hxpos).mp hcrit i)
  rw [abs_mul,abs_of_pos (hxpos i),abs_mul,hsabs,one_mul,abs_of_pos (height_pos hxpos)] at he
  obtain ⟨hl,hu⟩ := height_dyadic_bounds N hN hx
  have hlx := mul_le_mul_of_nonneg_left (hx i).1 (abs_nonneg (m i))
  have hux := mul_le_mul_of_nonneg_left (hx i).2 (abs_nonneg (m i))
  constructor <;> nlinarith

end DirichletWeylBound.TriplePhaseGeometry
