module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinSpatialBounds
public import Mathlib.Analysis.Calculus.SmoothSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinSpatialDerivatives

open Complex EisensteinSpatialKernel EisensteinSpatialBounds NonholomorphicEisenstein
  PoincareSeries PoincareFourier KloostermanCosets
open scoped Topology ContDiff

/-- Positive-height real coordinate domain. -/
def upper : Set Plane := {p | 0 < p.2}

theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_snd

/-- Actual upper-half-plane coordinate adapter, using the standard total ofComplex map. -/
def toUpper (p : Plane) : UpperHalfPlane := UpperHalfPlane.ofComplex (⟨p.1,p.2⟩ : ℂ)

theorem toUpper_eq_point (p : Plane) (hp : 0 < p.2) : toUpper p = point p.1 p.2 hp := by
  exact UpperHalfPlane.ofComplex_apply_of_im_pos hp

/-- The actual frozen Eisenstein function in real coordinates. -/
def eisensteinCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) : ℂ :=
  eisenstein χ s (toUpper p)

def rowWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (u : LeftCoset q) : ℂ :=
  (nebentypus χ (canonicalRepresentative u))⁻¹

def summandCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * base (row u 0) (row u 1) s p

def dxCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * dx (row u 0) (row u 1) s p

def dyCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * dy (row u 0) (row u 1) s p

def dxxCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * dxx (row u 0) (row u 1) s p

def dxyCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * dxy (row u 0) (row u 1) s p

def dyyCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) (p : Plane) : ℂ :=
  rowWeight χ u * dyy (row u 0) (row u 1) s p

theorem row_nonzero {q : ℕ} (u : LeftCoset q) :
    (row u 0 : ℝ) ≠ 0 ∨ (row u 1 : ℝ) ≠ 0 := by
  by_contra h
  push Not at h
  have hr : row u = 0 := by
    ext i
    fin_cases i
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have H := one_le_norm_row u
  rw [hr,norm_zero] at H
  norm_num at H

theorem row_denom_pos {q : ℕ} (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    0 < denom (row u 0) (row u 1) p := denom_pos (row_nonzero u) p hp

theorem row_norm_sq {q : ℕ} (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    ‖(row u 0 : ℂ)*(point p.1 p.2 hp : ℂ)+(row u 1 : ℂ)‖^2 =
      denom (row u 0) (row u 1) p := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,point,denom]
  ring

/-- Exact identification of the real-coordinate expression with each genuine left-coset summand. -/
theorem summandCoord_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    summandCoord χ s u p = summand χ s u (toUpper p) := by
  rw [toUpper_eq_point p hp,summand_canonical,im_smul_eq_div_norm_sq]
  rw [summandCoord,base_eq_cpow _ _ _ _ hp (row_denom_pos u p hp)]
  congr 2
  congr 1
  rw [← row_norm_sq u p hp]
  rfl

theorem eisensteinCoord_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    eisensteinCoord χ s p = ∑' u : LeftCoset q, summandCoord χ s u p := by
  simp_rw [summandCoord_eq χ s _ p hp]
  rfl

theorem hasFDerivAt_summandCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (summandCoord χ s u) (gradient (dxCoord χ s u p) (dyCoord χ s u p)) p := by
  have h := (hasFDerivAt_base (row u 0) (row u 1) s p hp.ne'
    (row_denom_pos u p hp).ne').const_mul (rowWeight χ u)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,dxCoord,dyCoord,real_smul]
  ring

theorem hasFDerivAt_dxCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (dxCoord χ s u) (gradient (dxxCoord χ s u p) (dxyCoord χ s u p)) p := by
  have h := (hasFDerivAt_dx (row u 0) (row u 1) s p hp.ne'
    (row_denom_pos u p hp).ne').const_mul (rowWeight χ u)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,dxxCoord,dxyCoord,real_smul]
  ring

theorem hasFDerivAt_dyCoord {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (dyCoord χ s u) (gradient (dxyCoord χ s u p) (dyyCoord χ s u p)) p := by
  have h := (hasFDerivAt_dy (row u 0) (row u 1) s p hp.ne'
    (row_denom_pos u p hp).ne').const_mul (rowWeight χ u)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [gradient,dxyCoord,dyyCoord,real_smul]
  ring

/-- Genuine individual Eisenstein-summand eigenvalue, prior to any infinite-sum interchange. -/
theorem summandCoord_eigenvalue {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (p : Plane) (hp : 0 < p.2) :
    -(p.2 : ℂ)^2*(dxxCoord χ s u p+dyyCoord χ s u p) = s*(1-s)*summandCoord χ s u p := by
  have h := congrArg (fun a : ℂ => rowWeight χ u*a)
    (base_eigenvalue (row u 0) (row u 1) s p hp.ne' (row_denom_pos u p hp).ne')
  dsimp [dxxCoord,dyyCoord,summandCoord]
  linear_combination h

/-- The genuine value, first derivatives and second derivatives, indexed for common majorants. -/
def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (u : LeftCoset q) : Fin 6 → Plane → ℂ :=
  ![summandCoord χ s u, dxCoord χ s u, dyCoord χ s u,
    dxxCoord χ s u, dxyCoord χ s u, dyyCoord χ s u]

theorem norm_rowWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (u : LeftCoset q) :
    ‖rowWeight χ u‖ = 1 := by simp [rowWeight,norm_inv,norm_nebentypus]

theorem jet_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (j : Fin 6) (p : Plane) (hp : 0 < p.2) :
    ‖jet χ s u j p‖ ≤ control s p.2 * ‖summandCoord χ s u p‖ := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := derivative_bounds (row u 0) (row u 1) s p hp
    (row_denom_pos u p hp).ne'
  have h0 := mul_le_mul_of_nonneg_right (one_le_control s hp)
    (norm_nonneg (base (row u 0) (row u 1) s p))
  fin_cases j
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h0
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h1
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h2
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h3
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h4
  · simpa [jet,summandCoord,dxCoord,dyCoord,dxxCoord,dxyCoord,dyyCoord,norm_mul,norm_rowWeight] using h5

theorem continuousAt_toUpper (p : Plane) (hp : 0 < p.2) : ContinuousAt toUpper p := by
  have hc : ContinuousAt (fun p : Plane => (⟨p.1,p.2⟩ : ℂ)) p := by
    have h : ContinuousAt (fun p : Plane => (p.1 : ℂ)+(p.2 : ℂ)*I) p := by fun_prop
    convert h using 1
    funext v
    exact Complex.ext (by simp) (by simp)
  have hsource : (⟨p.1,p.2⟩ : ℂ) ∈ UpperHalfPlane.ofComplex.source := by
    rw [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨point p.1 p.2 hp,rfl⟩
  change ContinuousAt (UpperHalfPlane.ofComplex ∘ fun v : Plane => (⟨v.1,v.2⟩ : ℂ)) p
  exact (UpperHalfPlane.ofComplex.continuousAt hsource).comp (x := p) hc

theorem continuousAt_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (j : Fin 6) (p : Plane) (hp : 0 < p.2) :
    ContinuousAt (jet χ s u j) p := by
  have hD : denom (row u 0) (row u 1) p ≠ 0 := (row_denom_pos u p hp).ne'
  have hDc : ContinuousAt (denom (row u 0) (row u 1)) p :=
    (hasFDerivAt_denom _ _ p).continuousAt
  have hbase : ContinuousAt (base (row u 0) (row u 1) s) p :=
    (hasFDerivAt_base _ _ s p hp.ne' hD).continuousAt
  have hX : ContinuousAt (scoreX (row u 0) (row u 1)) p :=
    (hasFDerivAt_scoreX _ _ p hD).continuousAt
  have hY : ContinuousAt (scoreY (row u 0) (row u 1)) p :=
    (hasFDerivAt_scoreY _ _ p hp.ne' hD).continuousAt
  fin_cases j
  · exact (hasFDerivAt_summandCoord χ s u p hp).continuousAt
  · exact (hasFDerivAt_dxCoord χ s u p hp).continuousAt
  · exact (hasFDerivAt_dyCoord χ s u p hp).continuousAt
  · change ContinuousAt (dxxCoord χ s u) p
    unfold dxxCoord dxx scoreXX
    fun_prop (disch := aesop)
  · change ContinuousAt (dxyCoord χ s u) p
    unfold dxyCoord dxy scoreXY
    fun_prop (disch := aesop)
  · change ContinuousAt (dyyCoord χ s u) p
    unfold dyyCoord dyy scoreYY
    fun_prop (disch := aesop)

/-- One summable family dominates every true spatial two-jet on a compact positive-height set. -/
theorem compact_jet_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    {K : Set Plane} (hK : IsCompact K) (hpos : ∀ p∈K, 0<p.2) :
    ∃ M : LeftCoset q → ℝ, Summable M ∧ ∀ u j p, p∈K → ‖jet χ s u j p‖ ≤ M u := by
  have hcont : ContinuousOn (fun p : Plane => (toUpper p,s)) K := by
    intro p hp
    exact ((continuousAt_toUpper p (hpos p hp)).prodMk continuousAt_const).continuousWithinAt
  obtain ⟨N,hN,hb⟩ := compact_majorant χ (hK.image_of_continuousOn hcont)
    (by rintro z ⟨p,hp,rfl⟩; exact hs)
  have hcontrol : ContinuousOn (fun p : Plane => control s p.2) K :=
    (continuousOn_control s).comp continuous_snd.continuousOn (fun p hp => hpos p hp)
  obtain ⟨B,hB⟩ := hK.bddAbove_image hcontrol
  refine ⟨fun u => max B 1*|N u|, hN.abs.mul_left _, ?_⟩
  intro u j p hp
  apply (jet_bound χ s u j p (hpos p hp)).trans
  apply mul_le_mul
  · exact (hB ⟨p,hp,rfl⟩).trans (le_max_left _ _)
  · rw [summandCoord_eq χ s u p (hpos p hp)]
    exact (hb u (toUpper p,s) ⟨p,hp,rfl⟩).trans (le_abs_self _)
  · exact norm_nonneg _
  · exact (zero_le_one : (0:ℝ)≤1).trans (le_max_right _ _)

end DirichletWeylBound.EisensteinSpatialDerivatives
