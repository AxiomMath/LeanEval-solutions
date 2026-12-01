module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinFourierJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinRegularizedContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinContinuedLaplacian

open Complex EisensteinSpatialKernel EisensteinSpatialDerivatives EisensteinLaplacian
open EisensteinFourierJetBounds FourierBesselSpatialJets EisensteinNonzeroContinuation
open EisensteinContinuation EisensteinRegularizedContinuation BesselKSpatialJets
open scoped Topology ContDiff

/-- The actual signed sum of every spatial Fourier jet. -/
def sumJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (j : Fin 6) (p : Plane) : ℂ :=
  ∑' n : ℤ, termJet χ n s j p

theorem summable_norm_jet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (j : Fin 6) (p : Plane) (hp : 0 < p.2) : Summable (fun n : ℤ => ‖termJet χ n s j p‖) := by
  obtain ⟨M,hM,hb⟩ := EisensteinFourierJetBounds.compact_spatial_majorant χ s
    (isCompact_singleton (x := p)) (by simpa using hp)
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n p (Set.mem_singleton p) j)

theorem summable_jet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (j : Fin 6) (p : Plane) (hp : 0 < p.2) : Summable (fun n : ℤ => termJet χ n s j p) :=
  (summable_norm_jet χ s j p hp).of_norm

theorem continuousOn_sumJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (j : Fin 6) : ContinuousOn (sumJet χ s j) upper := by
  have h : SummableLocallyUniformlyOn (fun n : ℤ => termJet χ n s j) upper := by
    apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_upper
    intro K hsub hK
    obtain ⟨M,hM,hb⟩ := EisensteinFourierJetBounds.compact_spatial_majorant χ s hK (fun p hp => hsub hp)
    exact ⟨M,hM,fun n p hp => hb n p hp j⟩
  apply ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h.hasSumLocallyUniformlyOn)).continuousOn
  exact Filter.Frequently.of_forall (fun t => continuousOn_finsetSum t (fun n _ => continuousOn_termJet χ n s j))

/-- Compact uniform derivative bounds justify each true Frechet series derivative. -/
theorem hasFDerivAt_sumJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (j jx jy : Fin 6)
    (hd : ∀ n p, p∈upper → HasFDerivAt (termJet χ n s j)
      (gradient (termJet χ n s jx p) (termJet χ n s jy p)) p)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s j) (gradient (sumJet χ s jx p) (sumJet χ s jy p)) p := by
  have h := hasFDerivAt_tsum_local hp hd (summable_jet χ s j p hp) (by
    intro K hsub hK
    obtain ⟨M,hM,hb⟩ := EisensteinFourierJetBounds.compact_spatial_majorant χ s hK (fun z hz => hsub hz)
    refine ⟨fun n => 2*M n,hM.mul_left 2,?_⟩
    intro n z hz
    apply (EisensteinSpatialBounds.norm_gradient_le _ _).trans
    linarith [hb n z hz jx,hb n z hz jy])
  rw [tsum_gradient (summable_jet χ s jx p hp) (summable_jet χ s jy p hp)] at h
  exact h

theorem hasFDerivAt_sum_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 0) (gradient (sumJet χ s 1 p) (sumJet χ s 2 p)) p :=
  hasFDerivAt_sumJet χ s 0 1 2 (fun n p hp => hasFDerivAt_termJet χ n s 0 1 2
    (fun hn => hasFDerivAt_mode hn (s-1/2)) p hp) p hp

theorem hasFDerivAt_sum_dx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 1) (gradient (sumJet χ s 3 p) (sumJet χ s 4 p)) p :=
  hasFDerivAt_sumJet χ s 1 3 4 (fun n p hp => hasFDerivAt_termJet χ n s 1 3 4
    (fun hn => hasFDerivAt_mode_x hn (s-1/2)) p hp) p hp

theorem hasFDerivAt_sum_dy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (sumJet χ s 2) (gradient (sumJet χ s 4 p) (sumJet χ s 5 p)) p :=
  hasFDerivAt_sumJet χ s 2 4 5 (fun n p hp => hasFDerivAt_termJet χ n s 2 4 5
    (fun hn => hasFDerivAt_mode_y hn (s-1/2)) p hp) p hp

/-- The actual Fourier sum is spatial C2 for each fixed spectral parameter. -/
theorem contDiffOn_sum_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContDiffOn ℝ 2 (sumJet χ s 0) upper := by
  have h1 : ContDiffOn ℝ 1 (sumJet χ s 1) upper :=
    contDiffOn_succ_of_gradient 0 (hasFDerivAt_sum_dx χ s)
      (contDiffOn_zero.mpr (continuousOn_sumJet χ s 3)) (contDiffOn_zero.mpr (continuousOn_sumJet χ s 4))
  have h2 : ContDiffOn ℝ 1 (sumJet χ s 2) upper :=
    contDiffOn_succ_of_gradient 0 (hasFDerivAt_sum_dy χ s)
      (contDiffOn_zero.mpr (continuousOn_sumJet χ s 4)) (contDiffOn_zero.mpr (continuousOn_sumJet χ s 5))
  exact contDiffOn_succ_of_gradient 1 (hasFDerivAt_sum_value χ s) h1 h2

theorem nonzeroPart_eq_sumJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) : nonzeroPart χ s p = sumJet χ s 0 p := by
  apply tsum_congr
  intro n
  exact (termJet_zero_eq χ n s p hp).symm

theorem contDiffOn_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContDiffOn ℝ 2 (nonzeroPart χ s) upper :=
  (contDiffOn_sum_value χ s).congr (fun p hp => nonzeroPart_eq_sumJet χ s p hp)

theorem hasFDerivAt_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (nonzeroPart χ s) (gradient (sumJet χ s 1 p) (sumJet χ s 2 p)) p := by
  apply (hasFDerivAt_sum_value χ s p hp).congr_of_eventuallyEq
  filter_upwards [isOpen_upper.mem_nhds hp] with z hz
  exact nonzeroPart_eq_sumJet χ s z hz

theorem partial_x {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (fun x => nonzeroPart χ s (x,y)) x = sumJet χ s 1 (x,y) :=
  (hasDerivAt_x (hasFDerivAt_nonzeroPart χ s (x,y) hy)).deriv

theorem partial_y {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (fun y => nonzeroPart χ s (x,y)) y = sumJet χ s 2 (x,y) :=
  (hasDerivAt_y (hasFDerivAt_nonzeroPart χ s (x,y) hy)).deriv

theorem partial_xx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun x => nonzeroPart χ s (x,y))) x = sumJet χ s 3 (x,y) := by
  rw [show deriv (fun x => nonzeroPart χ s (x,y)) = fun x => sumJet χ s 1 (x,y) from
    funext (fun x => partial_x χ s x y hy)]
  exact (hasDerivAt_x (hasFDerivAt_sum_dx χ s (x,y) hy)).deriv

theorem partial_yy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun y => nonzeroPart χ s (x,y))) y = sumJet χ s 5 (x,y) := by
  have he : deriv (fun y => nonzeroPart χ s (x,y)) =ᶠ[nhds y] (fun y => sumJet χ s 2 (x,y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact partial_y χ s x z hz
  rw [he.deriv_eq]
  exact (hasDerivAt_y (hasFDerivAt_sum_dy χ s (x,y) hy)).deriv

/-- The true differentiated nonzero series obeys the eigenvalue equation term by term. -/
theorem sumJet_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    -(p.2 : ℂ)^2*(sumJet χ s 3 p+sumJet χ s 5 p) = s*(1-s)*nonzeroPart χ s p := by
  change -(p.2 : ℂ)^2*((∑' n : ℤ,termJet χ n s 3 p)+(∑' n : ℤ,termJet χ n s 5 p)) = _
  rw [← (summable_jet χ s 3 p hp).tsum_add (summable_jet χ s 5 p hp),← tsum_mul_left]
  simp_rw [termJet_eigenvalue χ _ s p hp]
  rw [tsum_mul_left,nonzeroPart_eq_sumJet χ s p hp]
  rfl

theorem nonzeroPart_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    hyperbolicLaplacian (nonzeroPart χ s) p = s*(1-s)*nonzeroPart χ s p := by
  rw [hyperbolicLaplacian,partial_xx χ s p.1 p.2 hp,partial_yy χ s p.1 p.2 hp]
  exact sumJet_eigenvalue χ s p hp

/-- Real-coordinate derivatives of a genuine height power. -/
theorem hasFDerivAt_height (r : ℂ) (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (fun z : Plane => heightPower r z.2)
      (gradient 0 (r*heightPower (r-1) p.2)) p := by
  simpa only [one_mul,zero_mul] using! hasFDerivAt_separated
    (hasDerivAt_const p.1 (1 : ℂ)) (hasDerivAt_heightPower r hp)

theorem contDiffOn_height (r : ℂ) (n : ℕ) :
    ContDiffOn ℝ n (fun p : Plane => heightPower r p.2) upper := by
  induction n generalizing r with
  | zero => exact contDiffOn_zero.mpr ((continuousOn_heightPower r).comp continuous_snd.continuousOn (fun _ h => h))
  | succ n ih =>
    exact contDiffOn_succ_of_gradient n (hasFDerivAt_height r) contDiffOn_const (ContDiffOn.mul contDiffOn_const (ih (r-1)))

theorem height_eigenvalue (r : ℂ) {y : ℝ} (hy : 0 < y) :
    -(y : ℂ)^2*(r*(r-1)*heightPower (r-1-1) y) = r*(1-r)*heightPower r y := by
  have h1 : (y : ℂ)*heightPower (r-1-1) y = heightPower (r-1) y := by
    simpa only [sub_add_cancel] using height_mul_power (r-1-1) hy
  have h2 : (y : ℂ)*heightPower (r-1) y = heightPower r y := by
    simpa only [sub_add_cancel] using height_mul_power (r-1) hy
  linear_combination -(r*(r-1)*(y : ℂ))*h1-(r*(r-1))*h2

/-- A finite combination of the two constant solutions and the actual nonzero series. -/
def linearFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ) (p : Plane) : ℂ :=
  A*heightPower s p.2+B*heightPower (1-s) p.2+C*nonzeroPart χ s p

theorem contDiffOn_linearFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ) :
    ContDiffOn ℝ 2 (linearFamily χ s A B C) upper :=
  (ContDiffOn.add (ContDiffOn.mul contDiffOn_const (contDiffOn_height s 2))
    (ContDiffOn.mul contDiffOn_const (contDiffOn_height (1-s) 2))).add
      (ContDiffOn.mul contDiffOn_const (contDiffOn_nonzeroPart χ s))

theorem hasDerivAt_linearFamily_x {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => linearFamily χ s A B C (x,y)) (C*sumJet χ s 1 (x,y)) x := by
  simpa only [zero_add] using! (hasDerivAt_const x (A*heightPower s y+B*heightPower (1-s) y)).add
    ((hasDerivAt_x (hasFDerivAt_nonzeroPart χ s (x,y) hy)).const_mul C)

theorem hasDerivAt_linearFamily_y {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y => linearFamily χ s A B C (x,y))
      (A*(s*heightPower (s-1) y)+B*((1-s)*heightPower (1-s-1) y)+C*sumJet χ s 2 (x,y)) y :=
  (((hasDerivAt_heightPower s hy).const_mul A).add
    ((hasDerivAt_heightPower (1-s) hy).const_mul B)).add
      ((hasDerivAt_y (hasFDerivAt_nonzeroPart χ s (x,y) hy)).const_mul C)

theorem linearFamily_xx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun x => linearFamily χ s A B C (x,y))) x = C*sumJet χ s 3 (x,y) := by
  rw [show deriv (fun x => linearFamily χ s A B C (x,y)) = fun x => C*sumJet χ s 1 (x,y) from
    funext (fun x => (hasDerivAt_linearFamily_x χ s A B C x y hy).deriv)]
  exact ((hasDerivAt_x (hasFDerivAt_sum_dx χ s (x,y) hy)).const_mul C).deriv

theorem linearFamily_yy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ)
    (x y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun y => linearFamily χ s A B C (x,y))) y =
      A*(s*((s-1)*heightPower (s-1-1) y))+
        B*((1-s)*((1-s-1)*heightPower (1-s-1-1) y))+C*sumJet χ s 5 (x,y) := by
  have he : deriv (fun y => linearFamily χ s A B C (x,y)) =ᶠ[nhds y]
      (fun y => A*(s*heightPower (s-1) y)+B*((1-s)*heightPower (1-s-1) y)+C*sumJet χ s 2 (x,y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact (hasDerivAt_linearFamily_y χ s A B C x z hz).deriv
  rw [he.deriv_eq]
  exact (((((hasDerivAt_heightPower (s-1) hy).const_mul s).const_mul A).add
    (((hasDerivAt_heightPower (1-s-1) hy).const_mul (1-s)).const_mul B)).add
      ((hasDerivAt_y (hasFDerivAt_sum_dy χ s (x,y) hy)).const_mul C)).deriv

/-- Linearity is applied only after both actual second derivatives have been justified. -/
theorem linearFamily_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s A B C : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    hyperbolicLaplacian (linearFamily χ s A B C) p = s*(1-s)*linearFamily χ s A B C p := by
  rw [hyperbolicLaplacian,linearFamily_xx χ s A B C p.1 p.2 hp,linearFamily_yy χ s A B C p.1 p.2 hp]
  unfold linearFamily
  have h0 := height_eigenvalue s hp
  have h1 := height_eigenvalue (1-s) hp
  have h2 := sumJet_eigenvalue χ s p hp
  linear_combination A*h0+B*h1+C*h2

theorem continuedE_eq_linearFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    continuedE χ s = linearFamily χ s 1 (scatteringFactor χ s*riemannZeta (2*s-1)) 1 := by
  funext p
  unfold continuedE constantTerm linearFamily heightPower
  ring

theorem contDiffOn_continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContDiffOn ℝ 2 (continuedE χ s) upper := by
  rw [continuedE_eq_linearFamily]
  exact contDiffOn_linearFamily χ s _ _ _

/-- The literal continued Eisenstein Fourier expression is a genuine spatial eigenfunction. -/
theorem continuedE_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    hyperbolicLaplacian (continuedE χ s) p = s*(1-s)*continuedE χ s p := by
  rw [continuedE_eq_linearFamily]
  exact linearFamily_eigenvalue χ s _ _ _ p hp

theorem regularizedE_eq_linearFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    regularizedE χ s = linearFamily χ s (s-1)
      (scatteringFactor χ s*EisensteinZetaRegularization.shiftedZeta s) (s-1) := by
  funext p
  unfold regularizedE linearFamily heightPower
  ring

theorem contDiffOn_regularizedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ContDiffOn ℝ 2 (regularizedE χ s) upper := by
  rw [regularizedE_eq_linearFamily]
  exact contDiffOn_linearFamily χ s _ _ _

/-- The same literal Laplacian identity holds for the genuinely regularized function at s=1. -/
theorem regularizedE_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Plane) (hp : 0 < p.2) :
    hyperbolicLaplacian (regularizedE χ s) p = s*(1-s)*regularizedE χ s p := by
  rw [regularizedE_eq_linearFamily]
  exact linearFamily_eigenvalue χ s _ _ _ p hp

end DirichletWeylBound.EisensteinContinuedLaplacian
