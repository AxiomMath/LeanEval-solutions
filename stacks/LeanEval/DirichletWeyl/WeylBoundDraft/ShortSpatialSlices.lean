module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpatialAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshTailCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortSpatialSlices
open Complex MeasureTheory Set Filter CoupledPoissonWeight TriplePhaseIntegral
open scoped ContDiff Topology

lemma smooth_first {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hy₂ : 0 < y₂) (v : ℝ) :
    ContDiffOn ℝ ∞ (fun y₁ => ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v) (Ioi 0) := by
  have hp : ContDiff ℝ ∞ (fun y₁ : ℝ => (y₁,(y₂,v)) : ℝ → ShortPacketJoint.Domain) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  intro y hy
  have hh := (ShortSpatialAmplitude.contDiffOn_amplitude χ hΔ hDT).contDiffAt
    (ShortPacketJoint.isOpen_region.mem_nhds (show (y,(y₂,v)) ∈ ShortPacketJoint.region from ⟨hy,hy₂⟩))
  exact (hh.comp y hp.contDiffAt).contDiffWithinAt

/-- The genuine dilation cancels the normalized y₁-derivative, uniformly in both GL₂ scales. -/
lemma exists_dilated_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y y₂ v z : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y → 0 < y₂ → (1/2:ℝ) ≤ z →
      ‖iteratedDeriv k (fun z => ShortCoshAmplitude.amplitude χ T Δ (Y*z) y₂ v) z‖ ≤
        C/(1+|v|)^2 := by
  obtain ⟨C,hC,hb⟩ := ShortCoshMixedJets.exists_mixed_schwartz 2 0 k 0
  refine ⟨C*2^k,by positivity,?_⟩
  intro q χ T Δ Y y₂ v z hΔ hDT hY hy₂ hz
  have hz0 : 0 < z := by linarith
  rw [RescaledMinusJets.iteratedDeriv_dilate (smooth_first χ hΔ hDT hy₂ v) hY hz0,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hY k)]
  have h := hb χ T Δ (Y*z) y₂ v hΔ hDT (mul_pos hY hz0) hy₂
  simp only [pow_zero,mul_one,iteratedDeriv_zero] at h
  have hd : 0 < (1+|v|)^2 := by positivity
  have he : (Y/2)^k*‖iteratedDeriv k (fun y₁ => ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v) (Y*z)‖ ≤
      (Y*z)^k*‖iteratedDeriv k (fun y₁ => ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v) (Y*z)‖ := by
    gcongr
    nlinarith
  have hh := he.trans h
  rw [div_pow] at hh
  apply (le_div_iff₀ hd).mpr
  have hh' := (le_div_iff₀ hd).mp hh
  have hp : (0:ℝ)<2^k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hh' hp.le
  field_simp at hmul ⊢
  nlinarith

lemma exists_profile_slice_bound (N : ℕ) : ∃ D : ℝ, 0 < D ∧
    ∀ j ≤ N, ∀ y ∈ crossBox, ∀ u ∈ Icc (1/2:ℝ) 2,
      ‖iteratedDeriv j (fun z => (DyadicRescale.profile (point z y) : ℂ)) u‖ ≤ D := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => (DyadicRescale.profile (point p.1 p.2) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).comp
      (CoordinateIntegral.coordinateLinearEquiv (0:Fin 3)).toContinuousLinearEquiv.contDiff
  have hc : Continuous (fun p : ℝ × (Fin 2 → ℝ) => ∑ j ∈ Finset.range (N+1),
      ‖iteratedFDeriv ℝ j (fun z => (DyadicRescale.profile (point z p.2) : ℂ)) p.1‖) :=
    continuous_finsetSum _ (fun j _ => (JointSmoothIntegral.contDiff_partial_jets hs j).continuous.norm)
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod (isCompact_Icc : IsCompact crossBox)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|+1,by positivity,?_⟩
  intro j hj y hy u hu
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ ∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i (fun z => (DyadicRescale.profile (point z y) : ℂ)) u‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i (fun z => (DyadicRescale.profile (point z y) : ℂ)) u‖| := le_abs_self _
    _ ≤ D := hD (u,y) ⟨hu,hy⟩
    _ ≤ |D|+1 := by linarith [le_abs_self D]

/-- Actual first-coordinate jets of the complete compact amplitude have integrable v decay. -/
theorem exists_slice_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ →
      ∀ j ≤ N, ∀ y ∈ crossBox, ∀ u ∈ Icc (1/2:ℝ) 2,
        ‖iteratedDeriv j (fun z => ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v (point z y)) u‖ ≤
          C/(1+|v|)^2 := by
  choose A hA hAb using exists_dilated_bound
  obtain ⟨D,hD,hDb⟩ := exists_profile_slice_bound N
  let B : ℝ := 1+∑ i ∈ Finset.range (N+1), A i
  have hB : 0 < B := by
    have hh : 0 ≤ ∑ i ∈ Finset.range (N+1), A i := Finset.sum_nonneg (fun i _ => (hA i).le)
    dsimp [B]; linarith
  have hAB (i : ℕ) (hi : i ≤ N) : A i ≤ B := by
    have hh := Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_range.mpr (by omega : i<N+1))
    dsimp [B]
    linarith
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ j hj y hy u hu
  have h0 : 0 < y 0 := by have := hy.1 0; linarith
  have h1 : 0 < y 1 := by have := hy.1 1; linarith
  have hYY := mul_pos hY₂ (mul_pos h0 h1)
  have hf : ContDiffOn ℝ ∞ (fun z => ShortCoshAmplitude.amplitude χ T Δ (Y₁*z) (Y₂*(y 0*y 1)) v) (Ioi 0) :=
    (smooth_first χ hΔ hDT hYY v).comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ hz => mul_pos hY₁ hz)
  have hp := (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).comp (contDiff_point y)
  have he : (fun z => ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v (point z y)) =
      fun z => (DyadicRescale.profile (point z y) : ℂ)*
        ShortCoshAmplitude.amplitude χ T Δ (Y₁*z) (Y₂*(y 0*y 1)) v := by
    funext z
    exact ShortSpatialAmplitude.amplitude_eq χ T Δ Y₁ Y₂ v (point z y)
  rw [he]
  apply (CoshTailCoefficients.norm_iteratedDeriv_mul_le hp.contDiffOn hf (by linarith [hu.1]) j).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*D*(B/(1+|v|)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
      gcongr
      · exact hDb i (hij.trans hj) y hy u hu
      · exact (hAb (j-i) χ T Δ Y₁ (Y₂*(y 0*y 1)) v u hΔ hDT hY₁ hYY hu.1).trans
          (div_le_div_of_nonneg_right (hAB (j-i) (by omega)) (by positivity))
    _ = 2^j*D*B/(1+|v|)^2 := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ 2^N*D*B/(1+|v|)^2 := by gcongr; norm_num

end DirichletWeylBound.ShortSpatialSlices
