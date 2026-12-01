module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPoissonWeight

open Complex MeasureTheory Set Filter
open MultidimensionalPoisson KloostermanPoisson
open scoped Topology FourierTransform RealInnerProductSpace ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Positive orthant, the natural domain of the coupled Mellin variables. -/
def positive : Set Space := {x | ∀ i, 0 < x i}

/-- A fixed nontrivial smooth window, supported between 1 and 2. -/
def bump : ContDiffBump (3/2 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def window (x : ℝ) : ℝ := bump x

theorem contDiff_window : ContDiff ℝ ∞ window := bump.contDiff

theorem window_nonneg (x : ℝ) : 0 ≤ window x := bump.nonneg

theorem window_le_one (x : ℝ) : window x ≤ 1 := bump.le_one

theorem window_one {x : ℝ} (hx : x ∈ Icc (5/4 : ℝ) (7/4)) : window x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |x-3/2| ≤ 1/4
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem window_support {x : ℝ} (hx : window x ≠ 0) : x ∈ Ioo (1 : ℝ) 2 := by
  have h : x ∈ Function.support bump := hx
  rw [bump.support_eq,Metric.mem_ball,Real.dist_eq] at h
  change |x-3/2| < 1/2 at h
  have h' := abs_lt.mp h
  exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

/-- Actual product cutoff at the three dyadic scales. -/
def cutoff (N : Fin 3 → ℝ) (x : Space) : ℝ := ∏ i, window (x i / N i)

def box (N : Fin 3 → ℝ) : Set Space := {x | ∀ i, x i ∈ Icc (N i) (2*N i)}

theorem contDiff_coordinate (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff

theorem contDiff_cutoff (N : Fin 3 → ℝ) : ContDiff ℝ ∞ (cutoff N) := by
  unfold cutoff
  apply contDiff_prod
  intro i _
  exact contDiff_window.comp ((contDiff_coordinate i).div_const (N i))

theorem cutoff_support_subset {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    Function.support (cutoff N) ⊆ box N := by
  intro x hx i
  have hw : window (x i / N i) ≠ 0 := by
    intro h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have h := window_support hw
  exact ⟨by simpa using (le_of_lt ((lt_div_iff₀ (hN i)).mp h.1)),
    le_of_lt ((div_lt_iff₀ (hN i)).mp h.2)⟩

theorem isCompact_box (N : Fin 3 → ℝ) : IsCompact (box N) := by
  have h : IsCompact {x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (N i) (2*N i)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he : box N = WithLp.toLp 2 '' {x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (N i) (2*N i)} := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

theorem tsupport_cutoff_subset {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    tsupport (cutoff N) ⊆ box N :=
  closure_minimal (cutoff_support_subset hN) (isCompact_box N).isClosed

theorem hasCompactSupport_cutoff {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    HasCompactSupport (cutoff N) :=
  (isCompact_box N).of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff_subset hN)

theorem box_subset_positive {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) : box N ⊆ positive := by
  intro x hx i
  exact (hN i).trans_le (hx i).1

/-- The source argument 4π sqrt(x1*x2*x3)/c, with c fixed and positive. -/
def besselArgument (c : ℝ) (x : Space) : ℝ := 4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c

def firstVariable (q : ℕ) (x : Space) : ℝ := x 0/q

def secondVariable (q : ℕ) (d : ℝ) (x : Space) : ℝ := d^2*x 1*x 2/(q : ℝ)^2

theorem firstVariable_pos {q : ℕ} [NeZero q] {x : Space} (hx : x ∈ positive) :
    0 < firstVariable q x := div_pos (hx 0) (by exact_mod_cast NeZero.pos q)

theorem secondVariable_pos {q : ℕ} [NeZero q] {d : ℝ} (hd : 0 < d)
    {x : Space} (hx : x ∈ positive) : 0 < secondVariable q d x := by
  unfold secondVariable
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (hx 1)) (hx 2))
    (sq_pos_of_pos (by exact_mod_cast NeZero.pos q))

theorem besselArgument_pos {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ positive) :
    0 < besselArgument c x := by
  unfold besselArgument
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)))) hc

theorem contDiff_firstVariable (q : ℕ) : ContDiff ℝ ∞ (firstVariable q) :=
  (contDiff_coordinate 0).div_const _

theorem contDiff_secondVariable (q : ℕ) (d : ℝ) : ContDiff ℝ ∞ (secondVariable q d) :=
  ((contDiff_const.mul (contDiff_coordinate 1)).mul (contDiff_coordinate 2)).div_const _

theorem contDiffAt_besselArgument (c : ℝ) {x : Space} (hx : x ∈ positive) :
    ContDiffAt ℝ ∞ (besselArgument c) x := by
  have hp : ContDiffAt ℝ ∞ (fun x : Space => x 0*x 1*x 2) x :=
    (((contDiff_coordinate 0).mul (contDiff_coordinate 1)).mul (contDiff_coordinate 2)).contDiffAt
  exact (contDiffAt_const.mul (hp.sqrt (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)).ne')).div_const c

/-- Genuine actual GL2 factors, retaining the shared spectral parameter t. -/
def afePair {q : ℕ} (χ : DirichletCharacter ℂ q) (t d : ℝ) (x : Space) : ℂ :=
  GL2AFEWeight.weight χ 1 t (firstVariable q x) *
    GL2AFEWeight.weight χ 2 t (secondVariable q d x)

theorem contDiffAt_afePair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {x : Space} (hx : x ∈ positive) :
    ContDiffAt ℝ ∞ (afePair χ t d) x := by
  apply ContDiffAt.mul
  · exact ((GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).contDiffAt
      (Ioi_mem_nhds (firstVariable_pos hx))).comp x (contDiff_firstVariable q).contDiffAt
  · exact ((GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).contDiffAt
      (Ioi_mem_nhds (secondVariable_pos hd hx))).comp x (contDiff_secondVariable q d).contDiffAt

/-- Fixed-t coupled integrand block; B's positive-axis smoothness is an explicit kernel interface. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (t d c : ℝ) (B : ℝ → ℂ) (x : Space) : ℂ :=
  afePair χ t d x * B (besselArgument c x)

theorem contDiffAt_amplitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℂ)
    (hB : ContDiffOn ℝ ∞ B (Ioi 0)) {x : Space} (hx : x ∈ positive) :
    ContDiffAt ℝ ∞ (amplitude χ t d c B) x :=
  (contDiffAt_afePair χ t hd hx).mul
    ((hB.contDiffAt (Ioi_mem_nhds (besselArgument_pos hc hx))).comp x
      (contDiffAt_besselArgument c hx))

/-- The concrete compactly supported spatial weight used in triple Poisson. -/
def spatialWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℂ) (x : Space) : ℂ :=
  (cutoff N x : ℂ) * amplitude χ t d c B x

theorem hasCompactSupport_spatialWeight {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t d c : ℝ) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℂ) :
    HasCompactSupport (spatialWeight χ t d c N B) :=
  ((hasCompactSupport_cutoff hN).comp_left (show Complex.ofReal 0 = 0 from rfl)).mul_right

theorem contDiff_spatialWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) :
    ContDiff ℝ ∞ (spatialWeight χ t d c N B) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (cutoff N)
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoff N)).contDiffAt).mul
      (contDiffAt_amplitude χ t hd hc B hB (box_subset_positive hN (tsupport_cutoff_subset hN hx)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [spatialWeight,hy,ofReal_zero,zero_mul,Pi.zero_apply]

/-- The actual weight promoted to a Schwartz function, with every smoothness premise visible. -/
def schwartzWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) : SchwartzMap Space ℂ :=
  (hasCompactSupport_spatialWeight χ t d c hN B).toSchwartzMap
    (contDiff_spatialWeight χ t hd hc hN B hB)

/-- The actual Fourier transform, evaluated at the source frequency m/c. -/
def spatialTransform {q : ℕ} (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℂ) (m : Fin 3 → ℤ) : ℂ :=
  𝓕 (spatialWeight χ t d c N B) (latticePoint 3 c⁻¹ m)

/-- Actual plus-sign Poisson for the constructed compactly supported fixed-t weight. -/
theorem poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N B m :=
  KloostermanPoisson.poisson_plus χ
    (schwartzWeight χ t hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB)

/-- The negative sign gives exactly χ(-1)G(-m1,m2,m3). -/
theorem poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, (χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N B m :=
  KloostermanPoisson.poisson_minus χ
    (schwartzWeight χ t hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB)

/-- Both sides of the plus identity are jointly absolutely summable in their integer triples. -/
theorem absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N B m‖) := by
  let f := schwartzWeight χ t hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB
  exact ⟨(summable_primal_plus χ f).norm,(summable_dual_plus χ f).norm⟩

/-- Both sides of the minus identity are jointly absolutely summable in their integer triples. -/
theorem absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℂ) (hB : ContDiffOn ℝ ∞ B (Ioi 0)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N B m‖) := by
  let f := schwartzWeight χ t hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB
  exact ⟨(summable_primal_minus χ f).norm,(summable_dual_minus χ f).norm⟩

/-- All-order integral regularity from explicit measurable, integrable derivative bounds.
The bounds are on actual iterated Fréchet derivatives and uniform in the spatial variable. -/
theorem contDiff_integral_of_dominated_jets (F : ℝ → Space → ℂ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hmeas : ∀ (k : ℕ) (x : Space), AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x))
    (hbound : ∀ k : ℕ, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ (t : ℝ) (x : Space), ‖iteratedFDeriv ℝ k (F t) x‖ ≤ g t) :
    ContDiff ℝ ∞ (fun x => ∫ t : ℝ, F t x) := by
  have hi (k : ℕ) (x : Space) : Integrable (fun t => iteratedFDeriv ℝ k (F t) x) := by
    obtain ⟨g,hg,hgF⟩ := hbound k
    exact hg.mono' (hmeas k x) (Eventually.of_forall (fun t => hgF t x))
  have hd (k : ℕ) (x : Space) :
      HasFDerivAt (fun y => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) y)
        (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x).curryLeft x := by
    let L : (Space [×(k+1)]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space [×k]→L[ℝ] ℂ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space) ℂ
    obtain ⟨g,hg,hgF⟩ := hbound (k+1)
    have hc : AEStronglyMeasurable (fun t => L (iteratedFDeriv ℝ (k+1) (F t) x)) :=
      L.continuous.comp_aestronglyMeasurable (hmeas (k+1) x)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F := fun y t => iteratedFDeriv ℝ k (F t) y)
      (F' := fun y t => L (iteratedFDeriv ℝ (k+1) (F t) y))
      (Filter.univ_mem) (Eventually.of_forall (hmeas k)) (hi k x) hc
      (Eventually.of_forall (fun t y _ => (L.norm_map _).trans_le (hgF t y))) hg
      (Eventually.of_forall (fun t y _ => (hF t).ftaylorSeries.fderiv k (by exact_mod_cast ENat.natCast_lt_top k) y))
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := volume)
      (E := Space [×(k+1)]→L[ℝ] ℂ) (F := Space →L[ℝ] Space [×k]→L[ℝ] ℂ)
      L.toLinearIsometry (fun t : ℝ => iteratedFDeriv ℝ (k+1) (F t) x)
    change (∫ t : ℝ, L (iteratedFDeriv ℝ (k+1) (F t) x)) =
      L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x) at hcomm
    change HasFDerivAt _ (L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x)) x
    rw [← hcomm]
    exact hd
  apply HasFTaylorSeriesUpTo.contDiff
    (f' := fun x k => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) x)
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply,ContinuousMultilinearMap.integral_apply (hi 0 x)]
    simp
  · intro k _ x
    exact hd k x
  · intro k _
    have hdiff : Differentiable ℝ (fun x => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) x) :=
      fun x => (hd k x).differentiableAt
    exact hdiff.continuous

/-- Explicit measurable derivative jets and integrable spatially uniform bounds.
This is an analytic domination obligation, not a smoothness assumption on the integral. -/
def DominatedJets (F : ℝ → Space → ℂ) : Prop :=
  (∀ (k : ℕ) (x : Space), AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x)) ∧
  ∀ k : ℕ, ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ (t : ℝ) (x : Space), ‖iteratedFDeriv ℝ k (F t) x‖ ≤ g t

/-- The real Gaussian factor t*h(t,y1,y2) with the two V factors left in the integrand. -/
def spectralFactor (T t : ℝ) : ℝ :=
  t * Real.exp (-(t/T)^2) * (t^2+1/4)/T^2

/-- Source Eq4.6 integrand, for an explicit kernel B(t,x). -/
def spectralIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℝ → ℂ) (t : ℝ) (x : Space) : ℂ :=
  (spectralFactor T t : ℂ) * spatialWeight χ t d c N (B t) x

/-- The genuine parameter integral: the shared-t GL2 weights remain inside it. -/
def integratedWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℝ → ℂ) (x : Space) : ℂ :=
  ∫ t : ℝ, spectralIntegrand χ T d c N B t x

theorem integratedWeight_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℝ → ℂ) (x : Space) :
    integratedWeight χ T d c N B x = (cutoff N x : ℂ) *
      ∫ t : ℝ, (spectralFactor T t : ℂ) *
        GL2AFEWeight.weight χ 1 t (x 0/q) *
        GL2AFEWeight.weight χ 2 t (d^2*x 1*x 2/(q : ℝ)^2) *
        B t (4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by
    dsimp [spectralIntegrand,spatialWeight,amplitude,afePair,firstVariable,secondVariable,besselArgument]
    ring)

theorem contDiff_spectralIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ContDiffOn ℝ ∞ (B t) (Ioi 0)) :
    ContDiff ℝ ∞ (spectralIntegrand χ T d c N B t) :=
  contDiff_const.mul (contDiff_spatialWeight χ t hd hc hN (B t) hB)

/-- The zeroth domination obligation ensures the parameter integral actually converges. -/
theorem integrable_spectralIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℝ → ℂ)
    (hJ : DominatedJets (spectralIntegrand χ T d c N B)) (x : Space) :
    Integrable (fun t => spectralIntegrand χ T d c N B t x) := by
  obtain ⟨g,hg,hgF⟩ := hJ.2 0
  have hm := hJ.1 0 x
  have hi : Integrable (fun t => iteratedFDeriv ℝ 0 (spectralIntegrand χ T d c N B t) x) :=
    hg.mono' hm (Eventually.of_forall (fun t => hgF t x))
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space) ℂ (fun i => Fin.elim0 i)).integrable_comp hi
  change Integrable (fun t : ℝ => iteratedFDeriv ℝ 0 (spectralIntegrand χ T d c N B t) x (fun i => Fin.elim0 i)) at h
  simpa only [iteratedFDeriv_zero_apply] using h

/-- Compact spatial support is inherited by the parameter integral, independently of t. -/
theorem hasCompactSupport_integratedWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℝ → ℂ) :
    HasCompactSupport (integratedWeight χ T d c N B) := by
  have h := ((hasCompactSupport_cutoff hN).comp_left (show Complex.ofReal 0 = 0 from rfl)).mul_right
    (f' := fun x => ∫ t : ℝ, (spectralFactor T t : ℂ) *
        GL2AFEWeight.weight χ 1 t (x 0/q) *
        GL2AFEWeight.weight χ 2 t (d^2*x 1*x 2/(q : ℝ)^2) *
        B t (4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c))
  refine (congrArg HasCompactSupport ?_).mpr h
  funext x
  exact integratedWeight_eq χ T d c N B x

/-- Actual all-order smoothness under measurable, integrable derivative domination. -/
theorem contDiff_integratedWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d c N B)) :
    ContDiff ℝ ∞ (integratedWeight χ T d c N B) :=
  contDiff_integral_of_dominated_jets _
    (fun t => contDiff_spectralIntegrand χ T t hd hc hN B (hB t)) hJ.1 hJ.2

/-- The coupled integrated weight is a Schwartz function with explicit analytic obligations. -/
def integratedSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d c N B)) : SchwartzMap Space ℂ :=
  (hasCompactSupport_integratedWeight χ T d c hN B).toSchwartzMap
    (contDiff_integratedWeight χ T hd hc hN B hB hJ)

def integratedTransform {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (N : Fin 3 → ℝ) (B : ℝ → ℝ → ℂ) (m : Fin 3 → ℤ) : ℂ :=
  𝓕 (integratedWeight χ T d c N B) (latticePoint 3 c⁻¹ m)

/-- Actual plus Poisson for the coupled parameter integral, with no integral-smoothness premise. -/
theorem integrated_poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N B)) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N B m :=
  KloostermanPoisson.poisson_plus χ
    (integratedSchwartz χ T hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB hJ)

theorem integrated_poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N B)) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, (χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N B m :=
  KloostermanPoisson.poisson_minus χ
    (integratedSchwartz χ T hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB hJ)

theorem integrated_absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (T : ℝ) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N B)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N B m‖) := by
  let f := integratedSchwartz χ T hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB hJ
  exact ⟨(summable_primal_plus χ f).norm,(summable_dual_plus χ f).norm⟩

theorem integrated_absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (T : ℝ) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N B)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N B (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N B m‖) := by
  let f := integratedSchwartz χ T hd (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN B hB hJ
  exact ⟨(summable_primal_minus χ f).norm,(summable_dual_minus χ f).norm⟩

/-- The actual plus Bessel kernel in Annals Eq4.6, before the t integration. -/
def plusKernel (t x : ℝ) : ℂ :=
  BesselJ.J (2*I*(t : ℂ)) x / (Real.cosh (Real.pi*t) : ℂ)

/-- The actual minus Bessel kernel in Annals Eq4.6. -/
def minusKernel (t x : ℝ) : ℂ :=
  BesselK.K (2*I*(t : ℂ)) x * (Real.sinh (Real.pi*t) : ℂ)

theorem contDiffOn_plusKernel (t : ℝ) : ContDiffOn ℝ ∞ (plusKernel t) (Ioi 0) :=
  (BesselSmooth.contDiffOn_J (ν := 2*I*(t : ℂ)) (by norm_num)).div_const _

theorem contDiffOn_minusKernel (t : ℝ) : ContDiffOn ℝ ∞ (minusKernel t) (Ioi 0) :=
  (BesselSmooth.contDiffOn_K (2*I*(t : ℂ))).mul contDiffOn_const

/-- An actual plus Schwartz weight: no Bessel regularity hypothesis remains. -/
def actualPlusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    SchwartzMap Space ℂ := schwartzWeight χ t hd hc hN (plusKernel t) (contDiffOn_plusKernel t)

def actualMinusSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    SchwartzMap Space ℂ := schwartzWeight χ t hd hc hN (minusKernel t) (contDiffOn_minusKernel t)

theorem actual_poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N (plusKernel t) (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N (plusKernel t) m :=
  poisson_plus χ t hd hN (plusKernel t) (contDiffOn_plusKernel t)

theorem actual_poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N (minusKernel t) (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, (χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N (minusKernel t) m :=
  poisson_minus χ t hd hN (minusKernel t) (contDiffOn_minusKernel t)

theorem actual_absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    Summable (fun n : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N (plusKernel t) (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N (plusKernel t) m‖) :=
  absolute_summability_plus χ t hd hN (plusKernel t) (contDiffOn_plusKernel t)

theorem actual_absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    Summable (fun n : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector n) *
      spatialWeight χ t d ((q*r : ℕ) : ℝ) N (minusKernel t) (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      spatialTransform χ t d ((q*r : ℕ) : ℝ) N (minusKernel t) m‖) :=
  absolute_summability_minus χ t hd hN (minusKernel t) (contDiffOn_minusKernel t)

/-- For the actual integrated plus transform, only the explicit dominated-jets obligation remains. -/
theorem actual_integrated_poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N plusKernel)) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N plusKernel (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N plusKernel m :=
  integrated_poisson_plus χ T hd hN plusKernel contDiffOn_plusKernel hJ

/-- The exact actual integrated minus transform, with the same explicit domination requirement. -/
theorem actual_integrated_poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N minusKernel)) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N minusKernel (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, (χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N minusKernel m :=
  integrated_poisson_minus χ T hd hN minusKernel contDiffOn_minusKernel hJ

theorem actual_integrated_absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (T : ℝ) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N plusKernel)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N plusKernel (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N plusKernel m‖) :=
  integrated_absolute_summability_plus χ T hd hN plusKernel contDiffOn_plusKernel hJ

theorem actual_integrated_absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (T : ℝ) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (hJ : DominatedJets (spectralIntegrand χ T d ((q*r : ℕ) : ℝ) N minusKernel)) :
    Summable (fun n : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N minusKernel (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N minusKernel m‖) :=
  integrated_absolute_summability_minus χ T hd hN minusKernel contDiffOn_minusKernel hJ

/-- The actual pair of GL2 weights is C-infinity throughout the positive orthant. -/
theorem contDiffOn_afePair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {d : ℝ} (hd : 0 < d) : ContDiffOn ℝ ∞ (afePair χ t d) positive :=
  fun _ hx => (contDiffAt_afePair χ t hd hx).contDiffWithinAt

end DirichletWeylBound.CoupledPoissonWeight
