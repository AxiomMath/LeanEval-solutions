module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortContour
open Complex Set MeasureTheory Filter CenteredExponentialMoments
open scoped Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

def integrand (T Δ u : ℝ) (z : ℂ) : ℂ :=
  AFEWeightedShortPacket.complexPacket T Δ χ j x z*z*BesselI.besseli (I*z) u

include hj hx in
lemma holomorphic {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {u : ℝ} (hu : 0<u) :
    DifferentiableOn ℂ (integrand χ j x T Δ u) {z : ℂ | z.im∈Icc (-5/4:ℝ) 0} := by
  intro z hz
  have hs : z∈GL2ExtendedHolomorphy.strip := by
    change |z.im|<3/2
    rw [abs_lt];constructor <;> linarith [hz.1,hz.2]
  have hr := (AFEWeightedShortPacket.analytic_complexPacket hΔ T χ j hj hx z hs).differentiableAt
  exact ((hr.mul differentiableAt_id).mul ((BesselIOrder.differentiableAt_besseli_order
    (by simp;linarith [hz.2]) hu).comp z (by fun_prop))).differentiableWithinAt

include hj hx in
/-- The true complex AFE multiplier adds only a polynomial to the centered short tails. -/
lemma exists_integrand_bound : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → ∀u : ℝ,0<u →
    ∀z : ℂ,z.im∈Icc (-5/4:ℝ) 0 → ‖integrand χ j x T Δ u z‖≤
      C*Real.exp u*(u/2)^(-z.im)*paired T (2*Δ) (4+2*j) z.re := by
  obtain ⟨A,hA,hb⟩ := ShortRootIContour.exists_integrand_bound
  obtain ⟨B,hB,hw⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  refine ⟨A*B*x^(-2:ℝ),by positivity,?_⟩
  intro T Δ hΔ u hu z hz
  have hs : z∈GL2ExtendedWeightBound.closedStrip := by
    change |z.im|≤3/2
    rw [abs_le];constructor <;> linarith [hz.1,hz.2]
  have he : integrand χ j x T Δ u z=ShortRootIContour.integrand T Δ u z*GL2ComplexWeight.weight χ j z x := by
    unfold integrand AFEWeightedShortPacket.complexPacket ShortRootIContour.integrand
    ring
  rw [he,norm_mul]
  calc
    _ ≤ (A*Real.exp u*(u/2)^(-z.im)*paired T (2*Δ) 4 z.re)*
        (B*(1+|z.re|)^(2*j)*x^(-2:ℝ)) :=
      mul_le_mul (hb T Δ hΔ u hu z hz) (hw χ z hs x hx) (norm_nonneg _) (by have ht := paired_nonneg T (2*Δ) 4 z.re; positivity)
    _ = _ := by
      unfold paired packet
      simp only [sub_neg_eq_add,pow_add]
      ring

include hj hx in
lemma shift {T Δ u : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hu : 0<u) :
    HorizontalContourShift.line (integrand χ j x T Δ u) 0=
      HorizontalContourShift.line (integrand χ j x T Δ u) (-5/4) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound χ j hj x hx
  let D : ℝ := C*Real.exp u*max 1 ((u/2)^(5/4:ℝ))
  have he : uIcc (0:ℝ) (-5/4)=Icc (-5/4:ℝ) 0 := by rw [uIcc_of_ge];norm_num
  have ht:=ShortRootIContour.tail_tends_zero hΔ hT (4+2*j)
  apply HorizontalContourShift.line_eq_of_majorant (integrand χ j x T Δ u) 0 (-5/4)
    (by simpa only [he] using holomorphic χ j hj x hx hΔ T hu) (fun t => D*paired T (2*Δ) (4+2*j) t)
    ((ShortRootIContour.integrable_tail hΔ hT (4+2*j)).const_mul D)
  · intro y hy t
    rw [he] at hy
    have h:=hb T Δ hΔ u hu ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,add_zero,
      add_im,mul_im,zero_add,mul_one] at h
    apply h.trans
    dsimp [D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ShortRootIContour.rpow_le_max (by positivity) (by linarith [hy.2]) (by linarith [hy.1])) (by positivity))
      (paired_nonneg _ _ _ _)
  · simpa using ht.1.const_mul D
  · simpa using ht.2.const_mul D

include hj hx in
lemma integrable_line {T Δ u y : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hu : 0<u)
    (hy : y∈Icc (-5/4:ℝ) 0) :
    Integrable (fun t : ℝ => integrand χ j x T Δ u ((t:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound χ j hj x hx
  have hc : Continuous (fun t : ℝ => integrand χ j x T Δ u ((t:ℂ)+(y:ℂ)*I)) :=
    (holomorphic χ j hj x hx hΔ T hu).continuousOn.comp_continuous (by fun_prop) (fun t => by simpa using hy)
  apply ((ShortRootIContour.integrable_tail hΔ hT (4+2*j)).const_mul (C*Real.exp u*(u/2)^(-y))).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  simpa using hb T Δ hΔ u hu ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)

end DirichletWeylBound.AFEWeightedShortContour
