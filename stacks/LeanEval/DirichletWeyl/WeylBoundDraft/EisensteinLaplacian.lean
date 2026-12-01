module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinSpatialDerivatives

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinLaplacian

open Complex EisensteinSpatialKernel EisensteinSpatialBounds EisensteinSpatialDerivatives PoincareSeries
open scoped Topology ContDiff

def sumJet {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (j : Fin 6) (p : Plane) : ℂ :=
  ∑' u : LeftCoset q, jet χ s u j p

theorem summable_norm_jet {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (j : Fin 6) (p : Plane) (hp : 0 < p.2) : Summable (fun u : LeftCoset q => ‖jet χ s u j p‖) := by
  obtain ⟨M,hM,hb⟩ := compact_jet_majorant χ hs (isCompact_singleton (x := p))
    (by intro z hz; simpa only [Set.mem_singleton_iff.mp hz] using hp)
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hb u j p (Set.mem_singleton p))

theorem summable_jet {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (j : Fin 6) (p : Plane) (hp : 0 < p.2) : Summable (fun u : LeftCoset q => jet χ s u j p) :=
  (summable_norm_jet χ hs j p hp).of_norm

theorem continuousOn_sumJet {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (j : Fin 6) : ContinuousOn (sumJet χ s j) upper := by
  have h : SummableLocallyUniformlyOn (fun u : LeftCoset q => jet χ s u j) upper := by
    apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_upper
    intro K hsub hK
    obtain ⟨M,hM,hb⟩ := compact_jet_majorant χ hs hK (fun p hp => hsub hp)
    exact ⟨M,hM,fun u p hp => hb u j p hp⟩
  apply ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    h.hasSumLocallyUniformlyOn)).continuousOn
  apply Filter.Frequently.of_forall
  intro t
  apply continuousOn_finsetSum t
  intro u hu p hp
  exact (continuousAt_jet χ s u j p hp).continuousWithinAt

/-- Local compact domination justifies true Frechet differentiation of a series. -/
theorem hasFDerivAt_tsum_local {α : Type*} {f : α → Plane → ℂ}
    {f' : α → Plane → Plane →L[ℝ] ℂ} {p : Plane} (hp : p∈upper)
    (hf : ∀ u z, z∈upper → HasFDerivAt (f u) (f' u z) z)
    (hf0 : Summable (fun u => f u p))
    (hb : ∀ K : Set Plane, K⊆upper → IsCompact K →
      ∃ M : α → ℝ, Summable M ∧ ∀ u z, z∈K → ‖f' u z‖≤M u) :
    HasFDerivAt (fun z => ∑' u, f u z) (∑' u, f' u p) p := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_upper p hp
  have hr2 : 0 < r/2 := by positivity
  have hclosed : Metric.closedBall p (r/2) ⊆ upper := by
    intro z hz
    apply hball
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  obtain ⟨M,hM,hbM⟩ := hb (Metric.closedBall p (r/2)) hclosed (isCompact_closedBall p (r/2))
  exact hasFDerivAt_tsum_of_isPreconnected hM Metric.isOpen_ball (convex_ball p (r/2)).isPreconnected
    (fun u z hz => hf u z (hclosed (Metric.ball_subset_closedBall hz)))
    (fun u z hz => hbM u z (Metric.ball_subset_closedBall hz))
    (Metric.mem_ball_self hr2) hf0 (Metric.mem_ball_self hr2)

/-- Summation commutes with the actual continuous linear coordinate-gradient map. -/
theorem tsum_gradient {α : Type*} {a b : α → ℂ} (ha : Summable a) (hb : Summable b) :
    (∑' u, gradient (a u) (b u)) = gradient (∑' u, a u) (∑' u, b u) := by
  have hm : Summable (fun u => gradient (a u) (b u)) :=
    (ha.norm.add hb.norm).of_norm_bounded (fun u => norm_gradient_le (a u) (b u))
  apply ContinuousLinearMap.ext
  intro v
  have H := (ContinuousLinearMap.apply ℝ ℂ v).hasSum hm.hasSum
  have hval := H.tsum_eq
  simp only [ContinuousLinearMap.apply_apply] at hval
  rw [← hval,gradient_apply]
  simp_rw [gradient_apply]
  rw [(ha.mul_left _).tsum_add (hb.mul_left _),tsum_mul_left,tsum_mul_left]

/-- A single interchange theorem applies to the value and both first partials. -/
theorem hasFDerivAt_sumJet {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (j jx jy : Fin 6)
    (hd : ∀ u p, p∈upper → HasFDerivAt (jet χ s u j)
      (gradient (jet χ s u jx p) (jet χ s u jy p)) p)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s j) (gradient (sumJet χ s jx p) (sumJet χ s jy p)) p := by
  have h := hasFDerivAt_tsum_local hp hd (summable_jet χ hs j p hp) (by
    intro K hsub hK
    obtain ⟨M,hM,hb⟩ := compact_jet_majorant χ hs hK (fun z hz => hsub hz)
    refine ⟨fun u => 2*M u, hM.mul_left 2, ?_⟩
    intro u z hz
    apply (norm_gradient_le _ _).trans
    linarith [hb u jx z hz,hb u jy z hz])
  rw [tsum_gradient (summable_jet χ hs jx p hp) (summable_jet χ hs jy p hp)] at h
  exact h

theorem hasFDerivAt_sum_value {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 0) (gradient (sumJet χ s 1 p) (sumJet χ s 2 p)) p :=
  hasFDerivAt_sumJet χ hs 0 1 2 (fun u p hp => hasFDerivAt_summandCoord χ s u p hp) p hp

theorem hasFDerivAt_sum_dx {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 1) (gradient (sumJet χ s 3 p) (sumJet χ s 4 p)) p :=
  hasFDerivAt_sumJet χ hs 1 3 4 (fun u p hp => hasFDerivAt_dxCoord χ s u p hp) p hp

theorem hasFDerivAt_sum_dy {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 2) (gradient (sumJet χ s 4 p) (sumJet χ s 5 p)) p :=
  hasFDerivAt_sumJet χ hs 2 4 5 (fun u p hp => hasFDerivAt_dyCoord χ s u p hp) p hp

/-- A continuous gradient field upgrades regularity by one genuine Frechet derivative. -/
theorem contDiffOn_succ_of_gradient {F A B : Plane → ℂ} (n : ℕ)
    (hF : ∀ p∈upper, HasFDerivAt F (gradient (A p) (B p)) p)
    (hA : ContDiffOn ℝ n A upper) (hB : ContDiffOn ℝ n B upper) :
    ContDiffOn ℝ (n+1) F upper := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn isOpen_upper.uniqueDiffOn).mpr
  refine ⟨by simp, ?_⟩
  refine ⟨fun p => gradient (A p) (B p), ?_, fun p hp => (hF p hp).hasFDerivWithinAt⟩
  exact (contDiffOn_const.smulRight hA).add (contDiffOn_const.smulRight hB)

/-- Actual spatial C2 regularity of the convergent left-coset series. -/
theorem contDiffOn_sum_value {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ContDiffOn ℝ 2 (sumJet χ s 0) upper := by
  have h1 : ContDiffOn ℝ 1 (sumJet χ s 1) upper :=
    contDiffOn_succ_of_gradient 0 (hasFDerivAt_sum_dx χ hs)
      (contDiffOn_zero.mpr (continuousOn_sumJet χ hs 3))
      (contDiffOn_zero.mpr (continuousOn_sumJet χ hs 4))
  have h2 : ContDiffOn ℝ 1 (sumJet χ s 2) upper :=
    contDiffOn_succ_of_gradient 0 (hasFDerivAt_sum_dy χ hs)
      (contDiffOn_zero.mpr (continuousOn_sumJet χ hs 4))
      (contDiffOn_zero.mpr (continuousOn_sumJet χ hs 5))
  exact contDiffOn_succ_of_gradient 1 (hasFDerivAt_sum_value χ hs) h1 h2

theorem contDiffOn_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ContDiffOn ℝ 2 (eisensteinCoord χ s) upper := by
  apply (contDiffOn_sum_value χ hs).congr
  intro p hp
  exact eisensteinCoord_eq_tsum χ s p hp

/-- Frechet differentiation of the actual ofComplex-coordinate Eisenstein function. -/
theorem hasFDerivAt_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (eisensteinCoord χ s) (gradient (sumJet χ s 1 p) (sumJet χ s 2 p)) p := by
  apply (hasFDerivAt_sum_value χ hs p hp).congr_of_eventuallyEq
  filter_upwards [isOpen_upper.mem_nhds hp] with z hz
  exact eisensteinCoord_eq_tsum χ s z hz

theorem partial_x {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    deriv (fun x => eisensteinCoord χ s (x,y)) x = sumJet χ s 1 (x,y) :=
  (hasDerivAt_x (hasFDerivAt_eisenstein χ hs (x,y) hy)).deriv

theorem partial_y {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    deriv (fun y => eisensteinCoord χ s (x,y)) y = sumJet χ s 2 (x,y) :=
  (hasDerivAt_y (hasFDerivAt_eisenstein χ hs (x,y) hy)).deriv

theorem partial_xx {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun x => eisensteinCoord χ s (x,y))) x = sumJet χ s 3 (x,y) := by
  have he : deriv (fun x => eisensteinCoord χ s (x,y)) = fun x => sumJet χ s 1 (x,y) :=
    funext (fun x => partial_x χ hs x y hy)
  rw [he]
  exact (hasDerivAt_x (hasFDerivAt_sum_dx χ hs (x,y) hy)).deriv

theorem partial_yy {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun y => eisensteinCoord χ s (x,y))) y = sumJet χ s 5 (x,y) := by
  have he : deriv (fun y => eisensteinCoord χ s (x,y)) =ᶠ[nhds y]
      (fun y => sumJet χ s 2 (x,y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact partial_y χ hs x z hz
  rw [he.deriv_eq]
  exact (hasDerivAt_y (hasFDerivAt_sum_dy χ hs (x,y) hy)).deriv

/-- Sign convention: the nonnegative hyperbolic Laplacian is -y²(∂x²+∂y²). -/
def hyperbolicLaplacian (F : Plane → ℂ) (p : Plane) : ℂ :=
  -(p.2 : ℂ)^2 * (deriv (deriv (fun x => F (x,p.2))) p.1 +
    deriv (deriv (fun y => F (p.1,y))) p.2)

/-- Literal differential eigenfunction identity for the genuine frozen Eisenstein function. -/
theorem eisenstein_eigenvalue {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    -(y : ℂ)^2 * (deriv (deriv (fun x => eisensteinCoord χ s (x,y))) x +
      deriv (deriv (fun y => eisensteinCoord χ s (x,y))) y) =
        s*(1-s)*eisensteinCoord χ s (x,y) := by
  rw [partial_xx χ hs x y hy,partial_yy χ hs x y hy]
  change -(y : ℂ)^2 * ((∑' u : LeftCoset q, dxxCoord χ s u (x,y))+
    ∑' u : LeftCoset q, dyyCoord χ s u (x,y)) = _
  have hxx : Summable (fun u : LeftCoset q => dxxCoord χ s u (x,y)) :=
    summable_jet χ hs 3 (x,y) hy
  have hyy : Summable (fun u : LeftCoset q => dyyCoord χ s u (x,y)) :=
    summable_jet χ hs 5 (x,y) hy
  rw [← hxx.tsum_add hyy, ← tsum_mul_left]
  simp_rw [summandCoord_eigenvalue χ s _ (x,y) hy]
  rw [tsum_mul_left,← eisensteinCoord_eq_tsum χ s (x,y) hy]

theorem hyperbolicLaplacian_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (p : Plane) (hp : 0 < p.2) :
    hyperbolicLaplacian (eisensteinCoord χ s) p = s*(1-s)*eisensteinCoord χ s p :=
  eisenstein_eigenvalue χ hs p.1 p.2 hp

end DirichletWeylBound.EisensteinLaplacian
