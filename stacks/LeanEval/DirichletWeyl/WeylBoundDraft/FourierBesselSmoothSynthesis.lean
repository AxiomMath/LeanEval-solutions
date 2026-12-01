module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselAllJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierBesselSmoothSynthesis

open Set Filter EisensteinSpatialKernel FourierBesselAllJets
open scoped Topology ContDiff

/-- Uniform subexponential growth of the signed Fourier coefficients, including zero. -/
def Subexponential (c : ℤ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
    ‖c n‖ ≤ C*Real.exp (δ*|(n : ℝ)|)

/-- The zero mode is excluded literally, with no condition on its stored coefficient. -/
def weightedJet (ν : ℂ) (c : ℤ → ℂ) (n : ℤ) (h k : ℕ) (p : Plane) : ℂ :=
  if n=0 then 0 else c n * mixedJet n ν h k p

def seriesJet (ν : ℂ) (c : ℤ → ℂ) (h k : ℕ) (p : Plane) : ℂ :=
  ∑' n : ℤ, weightedJet ν c n h k p

def synthesis (ν : ℂ) (c : ℤ → ℂ) (p : Plane) : ℂ := seriesJet ν c 0 0 p

lemma summable_band_bounds (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) :
    PlaneJetSeries.HasSummableBandBounds (weightedJet ν c) := by
  intro h k a b ha
  obtain ⟨C,hC,hcoef⟩ := hc (Real.pi*a/2) (by positivity)
  obtain ⟨D,hD,hjet⟩ := norm_mixedJet_exp_decay ν h k (b := b) ha
  refine ⟨fun n : ℤ => (C*D)*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi*a/2)*|(n : ℝ)|),
    by simpa only [mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp (h+k) (by positivity : 0 < Real.pi*a/2)).mul_left (C*D),?_⟩
  intro n p hp
  by_cases hn : n=0
  · simp only [weightedJet,ite_eq_left hn,norm_zero]
    positivity
  · simp only [weightedJet,ite_eq_right hn,norm_mul]
    calc
      _ ≤ (C*Real.exp ((Real.pi*a/2)*|(n : ℝ)|))*
          (D*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) :=
        mul_le_mul (hcoef n) (hjet n hn p hp) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (C*Real.exp ((Real.pi*a/2)*|(n : ℝ)|))*
          (D*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) =
          ((C*D)*|(n : ℝ)|^(h+k))*(Real.exp ((Real.pi*a/2)*|(n : ℝ)|)*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) by ring,
          ← Real.exp_add]
        congr 2
        ring

lemma mixed_derivatives (ν : ℂ) (c : ℤ → ℂ) :
    PlaneJetSeries.HasMixedDerivatives (weightedJet ν c) := by
  intro n h k p hp
  change HasFDerivAt (fun q => weightedJet ν c n h k q) _ p
  by_cases hn : n=0
  · simpa only [weightedJet,ite_eq_left hn,gradient,ContinuousLinearMap.smulRight_zero,add_zero]
      using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p
  · simp only [weightedJet,ite_eq_right hn]
    have H := (hasFDerivAt_mixedJet hn ν h k hp).const_mul (c n)
    refine H.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [gradient_apply, mul_add, mul_left_comm]

/-- Absolute convergence of every genuine mixed derivative series at every positive height. -/
theorem summable_norm_seriesJet (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) {p : Plane} (hp : 0 < p.2) :
    Summable (fun n => ‖weightedJet ν c n h k p‖) :=
  PlaneJetSeries.summable_norm (summable_band_bounds ν hc) h k hp

/-- Uniform convergence on every full positive-height band, including all mixed derivatives. -/
theorem tendstoUniformlyOn_seriesJet (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun s : Finset ℤ => fun p => ∑ n∈s, weightedJet ν c n h k p)
      (seriesJet ν c h k) atTop {p : Plane | p.2∈Icc a b} := by
  obtain ⟨M,hM,hb⟩ := summable_band_bounds ν hc h k a b ha
  exact tendstoUniformlyOn_tsum hM hb

/-- The original Fourier–Bessel series and every mixed jet are locally smooth. -/
theorem contDiffOn_seriesJet (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h k : ℕ) :
    ContDiffOn ℝ ∞ (seriesJet ν c h k) {p : Plane | 0 < p.2} :=
  PlaneJetSeries.contDiffOn_sumJet (summable_band_bounds ν hc) (mixed_derivatives ν c) h k

theorem contDiffOn_synthesis (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) :
    ContDiffOn ℝ ∞ (synthesis ν c) {p : Plane | 0 < p.2} := contDiffOn_seriesJet ν hc 0 0

theorem hasFDerivAt_seriesJet (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) {p : Plane} (hp : 0 < p.2) :
    HasFDerivAt (seriesJet ν c h k)
      (gradient (seriesJet ν c (h+1) k p) (seriesJet ν c h (k+1) p)) p :=
  PlaneJetSeries.hasFDerivAt_sumJet (summable_band_bounds ν hc) (mixed_derivatives ν c) h k hp

/-- Literal square-root K normalization of the actual nonzero Fourier series. -/
theorem synthesis_eq (ν : ℂ) (c : ℤ → ℂ) {p : Plane} (hp : 0 < p.2) :
    synthesis ν c p = ∑' n : ℤ, if n=0 then 0 else
      c n * (Real.sqrt p.2 : ℂ) * BesselK.K ν (FourierBesselSpatialJets.frequency n*p.2) *
        PoincareFourier.phase ((n : ℝ)*p.1) := by
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [weightedJet,hn]
  · simp only [weightedJet,ite_eq_right hn,mixedJet_zero,BesselKSpatialJets.radial_eq _ _ hp]
    ring

/-- Every classical mixed partial equals the absolutely convergent actual mixed-jet series. -/
theorem mixed_iteratedDeriv_synthesis (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv h (fun u => iteratedDeriv k (fun v => synthesis ν c (u,v)) y) x =
      seriesJet ν c h k (x,y) := by
  have hv : (fun u => iteratedDeriv k (fun v => synthesis ν c (u,v)) y) =
      (fun u => seriesJet ν c 0 k (u,y)) := by
    funext u
    simpa only [Nat.zero_add,PlaneJetSeries.sumJet,seriesJet,synthesis] using PlaneJetSeries.iteratedDeriv_sumJet_y
      (summable_band_bounds ν hc) (mixed_derivatives ν c) k 0 0 u hy
  rw [hv]
  simpa only [Nat.zero_add,PlaneJetSeries.sumJet,seriesJet,synthesis] using PlaneJetSeries.iteratedDeriv_sumJet_x
    (summable_band_bounds ν hc) (mixed_derivatives ν c) h 0 k x hy

lemma mixed_iteratedDeriv_weightedJet (ν : ℂ) (c : ℤ → ℂ) (n : ℤ)
    (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv h (fun u => iteratedDeriv k (fun v => weightedJet ν c n 0 0 (u,v)) y) x =
      weightedJet ν c n h k (x,y) := by
  have hv : (fun u => iteratedDeriv k (fun v => weightedJet ν c n 0 0 (u,v)) y) =
      (fun u => weightedJet ν c n 0 k (u,y)) := by
    funext u
    simpa only [Nat.zero_add] using PlaneJetSeries.iteratedDeriv_sequence_y
      (weightedJet ν c n) (mixed_derivatives ν c n) k 0 0 u hy
  rw [hv]
  simpa only [Nat.zero_add] using PlaneJetSeries.iteratedDeriv_sequence_x
    (weightedJet ν c n) (mixed_derivatives ν c n) h 0 k x hy

/-- Every mixed partial is obtained by differentiating the literal mode summands term by term. -/
theorem mixed_iteratedDeriv_tsum (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv h (fun u => iteratedDeriv k (fun v => synthesis ν c (u,v)) y) x =
      ∑' n : ℤ, iteratedDeriv h
        (fun u => iteratedDeriv k (fun v => weightedJet ν c n 0 0 (u,v)) y) x := by
  rw [mixed_iteratedDeriv_synthesis ν hc h k x hy]
  exact tsum_congr fun n => (mixed_iteratedDeriv_weightedJet ν c n h k x hy).symm

end DirichletWeylBound.FourierBesselSmoothSynthesis
