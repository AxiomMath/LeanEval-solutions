module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOriginalSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactUnitaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellMellinConvergence
open ProductMellin

/-- Exact broad density before its four-dimensional Mellin transform. -/
def density {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ)(z : Space 4) : ℂ :=
  F.value p z*(Real.exp (2*z 3):ℂ)*SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z

lemma continuous {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    Continuous (fun x : Space 4×ℝ=>density F p χ j l m σ s T Δ b Y₁ Y₂ u r R x.2 a x.1) := by
  have he : ContDiff ℝ ∞ (fun x : Space 4×ℝ=>(Real.exp (2*x.1 3):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul ((contDiff_coordinate 3).comp contDiff_fst)).exp)
  exact (((F.smooth p).comp contDiff_fst).mul he |>.mul
    (SinhShellDensityFrequency.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a)).continuous

/-- Genuine uniform convergence domination of the actual density, from its compact original
amplitude; the constant here may depend on the fixed analytic parameters. -/
theorem exists_weighted_bound {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u r R : ℝ)(a : Fin 3→ℝ)(v : Fin 4→ℂ) :
    ∃B : ℝ,0≤B ∧ ∀z y,‖Complex.exp (-∑i,v i*(z i:ℂ))*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R y a z‖≤
      F.supportSet.indicator (fun _=>B) z := by
  let G : Space 4×ℝ→ℂ := fun x=>
    (Complex.exp (-∑i,v i*(x.1 i:ℂ))*(F.value p x.1*(Real.exp (2*x.1 3):ℂ)))*
      AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a x
  have he : Continuous (fun x : Space 4×ℝ=>Complex.exp (-∑i,v i*(x.1 i:ℂ))) :=
    (Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction v)).comp continuous_fst
  have he2 : Continuous (fun x : Space 4×ℝ=>(Real.exp (2*x.1 3):ℂ)) :=
    Complex.ofRealCLM.continuous.comp (Real.continuous_exp.comp
      (continuous_const.mul ((contDiff_coordinate 3).continuous.comp continuous_fst)))
  have hG : Continuous G := (he.mul (((F.smooth p).continuous.comp continuous_fst).mul he2)).mul
    (AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a).continuous
  have hz (z : Space 4)(w : ℝ)(hw : (z,w)∉F.supportSet×ˢ Icc (1/2:ℝ) 2) : G (z,w)=0 := by
    by_cases hz : z∈F.supportSet
    · have he : AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 :=
        image_eq_zero_of_notMem_tsupport (fun hm=>hw ⟨hz,(AdmissibleShortSinhTransverseRetained.support
          χ j l m σ s T Δ b Y₁ Y₂ u r R a hm).2⟩)
      simp only [G,he,mul_zero]
    · have he : F.value p z=0 := image_eq_zero_of_notMem_tsupport (fun hm=>hz (F.support p hm))
      simp only [G,he,zero_mul,mul_zero]
  obtain ⟨B,hB,hbound⟩ := CompactUnitaryIntegral.exists_bound hG F.compact isCompact_Icc hz
  refine ⟨B,hB,?_⟩
  intro z y
  have he : (∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I)*G (z,w))=
      Complex.exp (-∑i,v i*(z i:ℂ))*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R y a z := by
    unfold density SinhShellTransverseDensity.density
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only [G]
    ring
  rw [←he]
  exact hbound _ (fun w=>by rw [Complex.norm_exp];simp) z

/-- Actual scalar-Mellin synthesis is jointly absolutely integrable before the transverse shift. -/
theorem integrable_joint {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {η : ℝ→ℂ}{c d : ℝ}(hη : ContDiff ℝ ∞ η)(hc : 0<c)(heta : Function.support η⊆Icc c d)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)
    (x U : ℝ)(a : Fin 3→ℝ)(v : Fin 4→ℂ) :
    Integrable (fun z : Space 4×ℝ=>ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) z.2*
      (Complex.exp (-∑i,v i*(z.1 i:ℂ))*ShortMellinSeparation.character
        ((x/U)*CubicPhaseMellin.ratio (expPoint z.1)) z.2*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R z.2 a z.1)) := by
  obtain ⟨B,hB,hbound⟩ := exists_weighted_bound F p χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a v
  have he := ((Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction v)).comp
    (continuous_fst : Continuous (fun z : Space 4×ℝ=>z.1))).measurable
  have hratio : Measurable (fun z : Space 4×ℝ=>(x/U)*CubicPhaseMellin.ratio (expPoint z.1)) := by
    simp_rw [CubicPhaseMellin.ratio_expPoint]
    have hcoords (i : Fin 4) := (contDiff_coordinate i).continuous.measurable
    unfold CubicPhaseMellin.linearRatio
    fun_prop
  have hchar := ShortMellinSeparation.measurable_character.comp (hratio.prodMk measurable_snd)
  apply CompactUnitaryIntegral.integrable_kernel_product
    ((he.mul hchar).mul (continuous F p χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a).measurable)
    F.compact hB _ (ShortExponentialMultiplier.integrable_kernel hη hc heta _)
  intro z y
  change ‖Complex.exp (-∑i,v i*(z i:ℂ))*ShortMellinSeparation.character
    ((x/U)*CubicPhaseMellin.ratio (expPoint z)) y*density F p χ j l m σ s T Δ b Y₁ Y₂ u r R y a z‖≤_
  rw [mul_right_comm,norm_mul,ShortMellinSeparation.norm_character,mul_one]
  exact hbound z y

end DirichletWeylBound.SinhShellMellinConvergence
