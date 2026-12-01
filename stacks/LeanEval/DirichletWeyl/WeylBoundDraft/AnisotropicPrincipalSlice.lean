module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalShearMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicHMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.EnvelopedDualIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalSlice
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The finite extra-y mean keeps its U factor and only a quadratic transverse weight. -/
theorem exists_mean_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (t : Space) (U : ℝ),1≤U →
      (∫y in Icc (-U) U,‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖) ≤
        C*(q:ℝ)^(c+ε)*U^(1+ε)*(1+‖t‖)^2 := by
  obtain ⟨C,hC,hb⟩ := PrincipalShearMean.exists_mean_bound c ε hc hc2 hε
  refine ⟨25*C,by positivity,?_⟩
  intro q _ hq χ hχ t U hU
  have hsum : 0≤∑i : Fin 4,|t i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have h := hb q hq χ hχ U hU t.ofLp
  rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc] at h
  simp only [shift_slice]
  calc
    _ ≤ C*(q:ℝ)^(c+ε)*(U+∑i : Fin 4,|t i|)^(1+ε) := h
    _ ≤ C*(q:ℝ)^(c+ε)*(U*(1+∑i : Fin 4,|t i|))^(1+ε) := by
      gcongr
      nlinarith
    _ = C*(q:ℝ)^(c+ε)*U^(1+ε)*(1+∑i : Fin 4,|t i|)^(1+ε) := by
      rw [Real.mul_rpow (by positivity) (by positivity)];ring
    _ ≤ C*(q:ℝ)^(c+ε)*U^(1+ε)*(25*(1+‖t‖)^2) := by
      gcongr
      exact EnvelopedDualIntegral.offset_bound hε.le hε1 t
    _ = _ := by ring

lemma continuous_joint {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (c : ℝ)
    (hc : 0<c) (hc2 : c<1/2) :
    Continuous (fun p : Space×ℝ => DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2)) := by
  have hv : Continuous (fun p : Space×ℝ => shift (fun _=>1-c) p.1 p.2) := by
    simp only [shift_slice,DualLProduct.verticalSlice]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply (DualAllPrimes.differentiableAt_principal hq χ hχ _ ?_ ?_).continuousAt.comp hv.continuousAt
  · intro i;rw [shift_re];linarith
  · intro i he
    have h := congrArg Complex.re he
    simp only [shift_re,one_re] at h
    linarith

/-- A measurable finite-y amplitude bounded by a genuine transverse envelope is integrable.
The hypothesis is a pointwise amplitude bound, not a dual-moment assumption. -/
theorem amplitude_norm_le {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (c : ℝ) (hc : 0<c) (hc2 : c<1/2) (t : Space) (U B D : ℝ) (hB : 0≤B)
    (hb : (∫y in Icc (-U) U,‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖)≤D)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Icc (-U) U)))
    (hgb : ∀y∈Icc (-U) U,‖g y‖≤B) :
    IntegrableOn (fun y => g y*DualAllPrimes.principal χ (shift (fun _=>1-c) t y)) (Icc (-U) U) ∧
    (∫y in Icc (-U) U,‖g y*DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖)≤B*D := by
  have hc : Continuous (fun y => DualAllPrimes.principal χ (shift (fun _=>1-c) t y)) := by
    simpa only [shift_slice] using PrincipalShearMean.continuous_slice hq χ hχ c hc hc2 t.ofLp
  have hi : IntegrableOn (fun y => B*‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖) (Icc (-U) U) :=
    (hc.norm.const_mul B).integrableOn_Icc
  have hm := hg.mul hc.aestronglyMeasurable
  have hp (y : ℝ) (hy : y∈Icc (-U) U) :
      ‖g y*DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖≤B*‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgb y hy) (norm_nonneg _)
  have hgi : IntegrableOn (fun y => g y*DualAllPrimes.principal χ (shift (fun _=>1-c) t y)) (Icc (-U) U) := by
    apply hi.mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hp y hy
  refine ⟨hgi,?_⟩
  calc
    _ ≤ ∫y in Icc (-U) U,B*‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖ :=
      setIntegral_mono_on hgi.norm hi measurableSet_Icc hp
    _ = B*(∫y in Icc (-U) U,‖DualAllPrimes.principal χ (shift (fun _=>1-c) t y)‖) := integral_const_mul _ _
    _ ≤ B*D := mul_le_mul_of_nonneg_left hb hB

end DirichletWeylBound.AnisotropicPrincipalSlice
