module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseIntegralShear
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhaseSeparatedDual
open Complex Real MeasureTheory Set ProductMellin PhaseIntegralShear
open scoped ContDiff

lemma shift_verticalLine (σ : Fin 4 → ℝ) (u : Space 4) (t : ℝ) :
    CubicPhaseMellin.shift (verticalLine σ u) t = verticalLine σ (translate u t) := by
  funext i
  fin_cases i <;> simp [CubicPhaseMellin.shift,verticalLine,translate,direction] <;> ring

lemma translate_verticalSlice (σ : Fin 4 → ℝ) (u : Space 4) (t : ℝ) :
    verticalLine σ (translate u t) = DualLProduct.verticalSlice σ u.ofLp t := by
  funext i
  fin_cases i <;> simp [verticalLine,translate,direction,DualLProduct.verticalSlice] <;> ring

/-- The genuine transformed profiles and a polynomially growing dual factor are absolutely integrable in all five variables. -/
theorem integrable_separated {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : ContDiff ℝ ∞ G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {f : ℝ → ℂ} {l r : ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l)
    (hfs : Function.support f ⊆ Icc l r) (σ : Fin 4 → ℝ)
    {H : Space 4 → ℂ} (hH : Continuous H) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hbound : ∀ u, ‖H u‖ ≤ C*(1+‖u‖)^N) :
    Integrable (fun p : ℝ × Space 4 => OneDimensionalMellin.spectrum f (-p.1)*
      verticalSpectrum G σ p.2*H (translate p.2 p.1)) := by
  have hft := (OneDimensionalMellin.integrable_weighted_spectrum hf hl hfs N).comp_neg
  obtain ⟨B,hB,hgt⟩ := UniformMellinDecay.uniform_weighted_integral hG ha hs
    (isCompact_singleton (x := σ)) N
  have hmajor := (hft.mul_prod (hgt σ (mem_singleton _)).1).const_mul (C*(1+‖direction‖)^N)
  have hbase := ((OneDimensionalMellin.integrable_spectrum hf hl hfs).comp_neg).mul_prod
    (integrable_verticalSpectrum hG ha hs σ)
  have hc : Continuous (fun p : ℝ × Space 4 => H (translate p.2 p.1)) := by
    apply hH.comp
    unfold translate
    fun_prop
  apply hmajor.mono' (hbase.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [] with p
  simp only [Pi.mul_apply]
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖OneDimensionalMellin.spectrum f (-p.1)‖*‖verticalSpectrum G σ p.2‖*
        (C*((1+‖direction‖)*(1+‖p.2‖)*(1+|p.1|))^N) := by
      gcongr
      exact (hbound _).trans (by gcongr; exact norm_translate_le p.2 p.1)
    _ = _ := by simp only [abs_neg,mul_pow]; ring

/-- Exact full-product phase separation; the spectral shear is genuinely volume preserving. -/
theorem integral_mul_ratio {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : ContDiff ℝ ∞ G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {f : ℝ → ℂ} {l r : ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l)
    (hfs : Function.support f ⊆ Icc l r) (σ : Fin 4 → ℝ)
    {H : Space 4 → ℂ} (hH : Continuous H) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hbound : ∀ u, ‖H u‖ ≤ C*(1+‖u‖)^N) :
    (∫ v : Space 4, verticalSpectrum (fun x => f (CubicPhaseMellin.ratio x)*G x) σ v*H v) =
      (2*π : ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum G σ u *
        ∫ t : ℝ, OneDimensionalMellin.spectrum f (-t)*H (translate u t) := by
  let R : ℝ × Space 4 → ℂ := fun p => OneDimensionalMellin.spectrum f (-p.1)*
    verticalSpectrum G σ p.2*H (translate p.2 p.1)
  let L : ℝ × Space 4 → ℂ := fun p => OneDimensionalMellin.spectrum f p.1*
    verticalSpectrum G σ (translate p.2 p.1)*H p.2
  have hR : Integrable R := integrable_separated hG ha hs hf hl hfs σ hH hC N hbound
  have he : R ∘ equivalence = L := by
    funext p
    simp [R,L,equivalence_apply,translate_translate]
  have hL : Integrable L := by
    rw [← he]
    exact measurePreserving_equivalence.integrable_comp_of_integrable hR
  have hint : (∫ p, L p) = ∫ p, R p := by
    rw [← he]
    exact measurePreserving_equivalence.integral_comp' R
  calc
    _ = (2*π : ℂ)⁻¹ * ∫ v : Space 4, ∫ t : ℝ, L (t,v) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      rw [verticalSpectrum,CubicPhaseMellin.mellin_mul_ratio hG.continuous ha hs hf hl hfs]
      simp_rw [shift_verticalLine]
      rw [mul_assoc,← integral_mul_const]
      rfl
    _ = (2*π : ℂ)⁻¹ * ∫ p, L p := by
      congr 1
      exact (integral_prod_symm _ hL).symm
    _ = (2*π : ℂ)⁻¹ * ∫ p, R p := by rw [hint]
    _ = (2*π : ℂ)⁻¹ * ∫ u : Space 4, ∫ t : ℝ, R (t,u) := by
      congr 1
      exact integral_prod_symm _ hR
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with u
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [R]
      ring

variable {q : ℕ} [NeZero q]

/-- Only fixed-conductor degree-four growth is needed for phase separation. -/
lemma exists_nonprincipal_line_bound (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : (ZMod q)ˣ) (u : Space 4),
      ‖SignedHDual.nonprincipal χ w (verticalLine σ u)‖ ≤ C*(1+‖u‖)^4 := by
  obtain ⟨a,ha,hσa,_⟩ := ProductMellinShift.exists_common_lower σ σ hσ hσ
  obtain ⟨C,hC,hb⟩ := HCoarseGrowth.exists_nonprincipal_bound hq χ hχ ha
  refine ⟨C*(1+‖σ‖)^4,by positivity,?_⟩
  intro w u
  calc
    _ ≤ C*‖verticalLine σ u‖^4 := hb w _ (by simpa [verticalLine] using hσa)
    _ ≤ C*((1+‖σ‖)*(1+‖u‖))^4 := by gcongr; exact ProductMellinShift.norm_verticalLine_le σ u
    _ = _ := by ring

/-- Actual nonprincipal H phase separation has absolute five-dimensional convergence. -/
theorem integrable_nonprincipal (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : ContDiff ℝ ∞ G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {f : ℝ → ℂ} {l r : ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l)
    (hfs : Function.support f ⊆ Icc l r) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Integrable (fun p : ℝ × Space 4 => OneDimensionalMellin.spectrum f (-p.1)*
      verticalSpectrum G σ p.2*SignedHDual.nonprincipal χ w (DualLProduct.verticalSlice σ p.2.ofLp p.1)) := by
  obtain ⟨C,hC,hb⟩ := exists_nonprincipal_line_bound hq χ hχ σ hσ
  simpa only [translate_verticalSlice] using integrable_separated hG ha hs hf hl hfs σ
    (ProductMellinShift.continuous_nonprincipal_line hq χ hχ w σ hσ) hC.le 4 (hb w)

/-- The exact full nonprincipal H integral is separated along its signed spectral line. -/
theorem nonprincipal_phase_identity (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : ContDiff ℝ ∞ G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hηone : ∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1)
    (P : ℝ) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    (∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) σ v*
      SignedHDual.nonprincipal χ w (verticalLine σ v)) =
      (2*π : ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum G σ u *
        ∫ t : ℝ, OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)*
          SignedHDual.nonprincipal χ w (DualLProduct.verticalSlice σ u.ofLp t) := by
  obtain ⟨C,hC,hb⟩ := exists_nonprincipal_line_bound hq χ hχ σ hσ
  rw [CubicPhaseMellin.phase_mul_eq η P hηone]
  simpa only [translate_verticalSlice] using integral_mul_ratio hG ha hs
    (CubicPhaseMellin.contDiff_phaseProfile hη P) hl
    ((CubicPhaseMellin.support_phaseProfile η P).trans hηs) σ
    (ProductMellinShift.continuous_nonprincipal_line hq χ hχ w σ hσ) hC.le 4 (hb w)

end DirichletWeylBound.PhaseSeparatedDual
