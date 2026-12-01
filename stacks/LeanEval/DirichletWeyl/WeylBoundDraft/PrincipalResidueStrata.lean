module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalResidueStrata
open Complex Real MeasureTheory Set ProductMellin PrincipalDualRegularization
open scoped Topology ContDiff FourierTransform

abbrev Free (S : Finset (Fin 4)) := {i : Fin 4 // i ∉ S}
abbrev Remaining (S : Finset (Fin 4)) := Free S → ℝ

/-- Only the unfixed coordinates carry Lebesgue measure. -/
def imaginary (S : Finset (Fin 4)) (y : Remaining S) : Space 4 :=
  WithLp.toLp 2 (fun i => if hi : i ∈ S then 0 else y ⟨i,hi⟩)

def realParts (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i ∈ S then 1 else σ i

/-- A genuine residue stratum fixes exactly the chosen complex coordinates to one. -/
def line (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S) : Fin 4 → ℂ :=
  verticalLine (realParts S σ) (imaginary S y)

@[simp] theorem line_mem (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S)
    {i : Fin 4} (hi : i ∈ S) : line S σ y i = 1 := by
  simp [line,verticalLine,realParts,imaginary,hi]

@[simp] theorem line_free (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S)
    (i : Free S) : line S σ y i = (σ i : ℂ)+(y i : ℂ)*I := by
  simp [line,verticalLine,realParts,imaginary,i.property]

theorem continuous_imaginary (S : Finset (Fin 4)) : Continuous (imaginary S) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa only [dite_eq_left hi] using (continuous_const : Continuous (fun _ : Remaining S => (0 : ℝ)))
  · simpa [hi] using continuous_apply (⟨i,hi⟩ : Free S)

theorem norm_le_imaginary (S : Finset (Fin 4)) (y : Remaining S) :
    ‖y‖ ≤ ‖imaginary S y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [imaginary,i.property] using PiLp.norm_apply_le (imaginary S y) i.val

theorem continuous_line (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) : Continuous (line S σ) :=
  (ProductMellinShift.continuous_verticalLine _).comp (continuous_imaginary S)

theorem continuous_verticalSpectrum {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) : Continuous (verticalSpectrum f σ) := by
  rw [verticalSpectrum_eq,spectrum_eq_fourier]
  exact (𝓕 (logSchwartz hf ha hs σ)).continuous.comp (continuous_const_smul _)

def denominator (S : Finset (Fin 4)) (s : Fin 4 → ℂ) : ℂ := ∏ i : Free S, (s i-1)

/-- The filled numerator is retained on all intersections of pole planes. -/
def integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S) : ℂ :=
  mellin f (line S σ y)*regularized χ (line S σ y)/denominator S (line S σ y)

def integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) : ℂ := ∫ y : Remaining S, integrand χ f S σ y

/-- Each unfixed linear denominator is separated from zero by the fixed real distance c. -/
theorem norm_factor_lower (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S)
    {c : ℝ} (hσ : ∀ i : Free S, c ≤ |σ i-1|) (i : Free S) :
    c ≤ ‖line S σ y i-1‖ := by
  apply (hσ i).trans
  simpa using Complex.abs_re_le_norm (line S σ y i-1)

theorem denominator_ne_zero (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S)
    {c : ℝ} (hc : 0 < c) (hσ : ∀ i : Free S, c ≤ |σ i-1|) :
    denominator S (line S σ y) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => norm_pos_iff.mp (hc.trans_le (norm_factor_lower S σ y hσ i)))

theorem norm_inv_denominator_le (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (y : Remaining S)
    {c : ℝ} (hc : 0 < c) (hσ : ∀ i : Free S, c ≤ |σ i-1|) :
    ‖(denominator S (line S σ y))⁻¹‖ ≤ (c⁻¹)^(Fintype.card (Free S)) := by
  rw [denominator,← Finset.prod_inv_distrib,norm_prod]
  calc
    _ ≤ ∏ _i : Free S, c⁻¹ := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hc (norm_factor_lower S σ y hσ i)
    _ = _ := by simp

/-- A true lower-dimensional inverse-power majorant, valid even in dimension zero. -/
theorem integrable_fifth (S : Finset (Fin 4)) (C : ℝ) :
    Integrable (fun y : Remaining S => C/(1+‖y‖)^5) := by
  have hn : Fintype.card (Free S) ≤ 4 := Fintype.card_subtype_le _
  have hd : (Module.finrank ℝ (Remaining S) : ℝ) < 5 := by
    simp only [Remaining,Module.finrank_pi]
    exact lt_of_le_of_lt (show (Fintype.card (Free S) : ℝ) ≤ 4 by exact_mod_cast hn) (by norm_num)
  have hi : Integrable (fun y : Remaining S => (1+‖y‖)^(-((5 : ℕ) : ℝ))) := integrable_one_add_norm hd
  simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv] using hi.const_mul C

/-- Fixed-parameter rapid decay survives restriction to every genuine residue stratum. -/
theorem exists_integrand_majorant {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ i : Free S, c ≤ |σ i-1|) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : Remaining S, ‖integrand χ f S σ y‖ ≤ A/(1+‖y‖)^5 := by
  have hrp : ∀ i, 1/2 < realParts S σ i := by
    intro i
    by_cases hi : i ∈ S
    · norm_num [realParts,hi]
    · simpa only [realParts,ite_eq_right hi] using hσ i
  obtain ⟨r,hr,hrσ,_⟩ := ProductMellinShift.exists_common_lower _ _ hrp hrp
  obtain ⟨C,hC,hR⟩ := PrincipalCoarseGrowth.exists_regularized_bound hq χ hχ hr
  obtain ⟨B,hB,hM⟩ := UniformMellinDecay.uniform_vertical_majorant hf ha hs
    (isCompact_singleton (x := realParts S σ)) 8 5
  let D := C*(2+‖realParts S σ‖)^8
  have hD : 0 < D := by dsimp [D]; positivity
  let E := (c⁻¹)^(Fintype.card (Free S))
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨D*E*B,by positivity,?_⟩
  intro y
  have hreg : ‖regularized χ (line S σ y)‖ ≤ D*(1+‖imaginary S y‖)^8 := by
    have hnorm : 1+‖line S σ y‖ ≤ (2+‖realParts S σ‖)*(1+‖imaginary S y‖) := by
      have hb := ProductMellinShift.norm_verticalLine_le (realParts S σ) (imaginary S y)
      change 1+‖verticalLine (realParts S σ) (imaginary S y)‖ ≤ _
      nlinarith [norm_nonneg (imaginary S y)]
    calc
      _ ≤ C*(1+‖line S σ y‖)^8 := hR _ (by simpa [line,verticalLine] using hrσ)
      _ ≤ C*((2+‖realParts S σ‖)*(1+‖imaginary S y‖))^8 := by gcongr
      _ = _ := by dsimp [D]; ring
  have hmel : (1+‖imaginary S y‖)^8 * ‖mellin f (line S σ y)‖ ≤ B/(1+‖imaginary S y‖)^5 :=
    hM _ (mem_singleton _) _
  calc
    ‖integrand χ f S σ y‖ = ‖mellin f (line S σ y)‖ * ‖regularized χ (line S σ y)‖ *
        ‖(denominator S (line S σ y))⁻¹‖ := by rw [integrand,div_eq_mul_inv,norm_mul,norm_mul]
    _ ≤ ‖mellin f (line S σ y)‖ * (D*(1+‖imaginary S y‖)^8) * E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hreg (norm_nonneg _))
        (norm_inv_denominator_le S σ y hc hsep) (norm_nonneg _) (by positivity)
    _ = D*E*((1+‖imaginary S y‖)^8*‖mellin f (line S σ y)‖) := by ring
    _ ≤ D*E*(B/(1+‖imaginary S y‖)^5) := mul_le_mul_of_nonneg_left hmel (by positivity)
    _ ≤ D*E*(B/(1+‖y‖)^5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left hB.le (by positivity)
      gcongr
      exact norm_le_imaginary S y
    _ = _ := by ring

/-- Actual continuity on a stratum, rather than restriction of an almost-everywhere representative. -/
theorem continuous_integrand {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ i : Free S, c ≤ |σ i-1|) :
    Continuous (integrand χ f S σ) := by
  have hm : Continuous (fun y : Remaining S => mellin f (line S σ y)) :=
    (continuous_verticalSpectrum hf ha hs (realParts S σ)).comp (continuous_imaginary S)
  have hR : Continuous (fun y : Remaining S => regularized χ (line S σ y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply (differentiableAt_regularized hq χ hχ _ ?_).continuousAt.comp (continuous_line S σ).continuousAt
    intro i
    by_cases hi : i ∈ S
    · norm_num [line_mem S σ y hi]
    · simpa [line,verticalLine,realParts,hi] using hσ i
  have hd : Continuous (fun y : Remaining S => denominator S (line S σ y)) := by
    unfold denominator
    exact continuous_finsetProd _ (fun i _ => ((continuous_apply i.val).comp (continuous_line S σ)).sub continuous_const)
  exact (hm.mul hR).div hd (fun y => denominator_ne_zero S σ y hc hsep)

/-- Absolute integrability on the actual remaining-coordinate measure, including every residue intersection. -/
theorem integrable_integrand {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (S : Finset (Fin 4)) (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ i : Free S, c ≤ |σ i-1|) :
    Integrable (integrand χ f S σ) := by
  obtain ⟨A,hA,hbound⟩ := exists_integrand_majorant hq χ hχ hf ha hs S σ hσ hc hsep
  exact (integrable_fifth S A).mono'
    (continuous_integrand hq χ hχ hf ha hs S σ hσ hc hsep).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The stratum has exactly the expected remaining dimension. -/
theorem card_free (S : Finset (Fin 4)) : Fintype.card (Free S) = 4-S.card := by
  simp [Free,Fintype.card_subtype_compl]

theorem finrank_remaining (S : Finset (Fin 4)) : Module.finrank ℝ (Remaining S) = 4-S.card := by
  simp only [Remaining,Module.finrank_pi,card_free]

/-- The zero-dimensional integral is the actual filled value, with unit measure. -/
theorem integral_univ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ)
    (σ : Fin 4 → ℝ) : integral χ f Finset.univ σ = mellin f (fun _ => 1)*regularized χ (fun _ => 1) := by
  let : IsEmpty (Free Finset.univ) := ⟨fun i => i.property (Finset.mem_univ _)⟩
  have hv : (volume : Measure (Remaining Finset.univ)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  rw [integral,hv,integral_dirac]
  have hl : line Finset.univ σ (0 : Remaining Finset.univ) = fun _ => 1 := by
    funext i
    exact line_mem _ _ _ (Finset.mem_univ i)
  simp [integrand,hl,denominator]

end DirichletWeylBound.PrincipalResidueStrata
