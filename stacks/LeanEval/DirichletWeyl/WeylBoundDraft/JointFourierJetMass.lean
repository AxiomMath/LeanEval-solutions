module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuantitativeMellinJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointFiberMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.JointFourierJetMass
open ProductMellin

/-- The actual Fourier integral in logarithmic coordinates, at the ordinary Mellin frequency. -/
def transform (G : Space 4×ℝ→ℂ)(t : Space 4)(y : ℝ) : ℂ :=
  𝓕 (fun z=>G (z,y)) ((2*Real.pi)⁻¹ • t)

lemma smooth {G : Space 4×ℝ→ℂ}(hG : ContDiff ℝ ∞ G)
    {K : Set (Space 4)}(hK : IsCompact K)(hz : ∀z y,z∉K → G (z,y)=0) :
    ContDiff ℝ ∞ (fun p : Space 4×ℝ=>transform G p.1 p.2) := by
  let F : (Space 4×ℝ)×Space 4→ℂ := fun p=>
    Complex.exp ((-2*Real.pi*inner ℝ p.2 ((2*Real.pi)⁻¹ • p.1.1):ℝ)*I)*G (p.2,p.1.2)
  have hh : ContDiff ℝ ∞ (fun p : (Space 4×ℝ)×Space 4=>
      -2*Real.pi*inner ℝ p.2 ((2*Real.pi)⁻¹ • p.1.1)) :=
    contDiff_const.mul (contDiff_snd.inner ℝ
      ((contDiff_fst.comp contDiff_fst).const_smul ((2*Real.pi)⁻¹)))
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.mul
    · apply Complex.contDiff_exp.comp
      exact (Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const
    · exact hG.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have h := JointSmoothIntegral.contDiff_integral_uniform_support volume hF hK
    (fun p z hz'=>by simp only [F,hz z p.2 hz',mul_zero])
  simpa only [transform,Real.fourier_eq',smul_eq_mul,F] using h

/-- A finite list of genuine jointly integrable jets controls the true degree-four weighted
Fourier mass, including integration over the untouched scalar frequency. -/
theorem exists_bound (ρ : Fin 4→ℝ) : ∃C : ℝ,0<C ∧
    ∀G : Space 4×ℝ→ℂ,ContDiff ℝ ∞ G → ∀K : Set (Space 4),IsCompact K →
    (∀z y,z∉K → G (z,y)=0) → ∀A : ℝ,0≤A →
    (∀j≤9,Integrable (fun p : Space 4×ℝ=>iteratedFDeriv ℝ j (fun z=>G (z,p.2)) p.1)) →
    (∀j≤9,(∫p : Space 4×ℝ,‖iteratedFDeriv ℝ j (fun z=>G (z,p.2)) p.1‖)≤A) →
    Integrable (fun p : Space 4×ℝ=>(1+‖verticalLine ρ p.1‖)^4*‖transform G p.1 p.2‖) ∧
    (∫p : Space 4×ℝ,(1+‖verticalLine ρ p.1‖)^4*‖transform G p.1 p.2‖)≤C*A := by
  classical
  obtain ⟨C,hC,hb⟩ := RapidVerticalMass.exists_bound ρ
  let D : ℝ := (1+2*Real.pi)^9*4^9*10
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨C*D*10,by positivity,?_⟩
  intro G hG K hK hz A hA hji hjm
  let J (j : ℕ)(p : Space 4×ℝ) := iteratedFDeriv ℝ j (fun z=>G (z,p.2)) p.1
  let B : ℝ→ℝ := fun y=>∑j∈Finset.range 10,∫z : Space 4,‖J j (z,y)‖
  have hB (y : ℝ) : 0≤B y := Finset.sum_nonneg (fun j _=>integral_nonneg (fun z=>norm_nonneg _))
  have hBi : Integrable B := by
    apply integrable_finsetSum
    intro j hj
    exact (hji j (by have := Finset.mem_range.mp hj;omega)).norm.integral_prod_right
  have hBm : (∫y : ℝ,B y)≤10*A := by
    rw [integral_finsetSum _ (fun j hj=>(hji j (by have := Finset.mem_range.mp hj;omega)).norm.integral_prod_right)]
    calc
      _ = ∑j∈Finset.range 10,∫p : Space 4×ℝ,‖J j p‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (integral_prod_symm _ (hji j (by have := Finset.mem_range.mp hj;omega)).norm).symm
      _ ≤ ∑_j∈Finset.range 10,A := Finset.sum_le_sum (fun j hj=>hjm j (by have := Finset.mem_range.mp hj;omega))
      _ = _ := by simp
  have hs (y : ℝ) : ContDiff ℝ ∞ (fun z=>G (z,y)) := hG.comp (contDiff_id.prodMk contDiff_const)
  have hc (y : ℝ) : HasCompactSupport (fun z=>G (z,y)) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply hK.isClosed.closure_subset_iff.mpr
    intro z hz'
    by_contra hn
    exact hz' (hz z y hn)
  have hrad (t : Space 4)(y : ℝ) : (1+‖t‖)^9*‖transform G t y‖≤D*B y := by
    have hj (j : ℕ)(hj : j≤9) : (∫z : Space 4,‖iteratedFDeriv ℝ j (fun z=>G (z,y)) z‖)≤B y :=
      Finset.single_le_sum (s := Finset.range 10) (a := j)
        (f := fun k=>∫z : Space 4,‖J k (z,y)‖)
        (fun k _=>integral_nonneg (fun z=>norm_nonneg _)) (Finset.mem_range.mpr (by omega))
    have h := QuantitativeMellinJets.fourier_bound (hs y) (hc y) 9 (hB y) hj ((2*Real.pi)⁻¹ • t)
    have he : ‖t‖=(2*Real.pi)*‖(2*Real.pi)⁻¹ • t‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*Real.pi)⁻¹)]
      field_simp
    have hn : 1+‖t‖≤(1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖) := by
      rw [he];nlinarith [norm_nonneg ((2*Real.pi)⁻¹ • t),Real.pi_pos]
    calc
      _ ≤ ((1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖))^9*‖transform G t y‖ := by gcongr
      _ = (1+2*Real.pi)^9*((1+‖(2*Real.pi)⁻¹ • t‖)^9*‖transform G t y‖) := by rw [mul_pow,mul_assoc]
      _ ≤ (1+2*Real.pi)^9*(4^9*(9+1:ℕ)*B y) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp [D];norm_num;ring
  let W : Space 4×ℝ→ℝ := fun p=>(1+‖verticalLine ρ p.1‖)^4*‖transform G p.1 p.2‖
  have hline : Continuous (verticalLine ρ) := continuous_pi (fun i=>continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hW : Continuous W := ((continuous_const.add (hline.comp continuous_fst).norm).pow 4).mul
    (smooth hG hK hz).continuous.norm
  have hW0 (p : Space 4×ℝ) : 0≤W p := by dsimp [W];positivity
  have hrow (y : ℝ) : Integrable (fun t : Space 4=>W (t,y)) ∧
      (∫t : Space 4,W (t,y))≤C*D*B y := by
    obtain ⟨hi,hm⟩ := hb (fun t=>transform G t y)
      ((smooth hG hK hz).continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (D*B y) (by positivity) (fun t=>hrad t y)
    exact ⟨hi,hm.trans_eq (by ring)⟩
  have h := JointFiberMass.bound hW.aestronglyMeasurable hW0 (hBi.const_mul (C*D))
    (fun y=>(hrow y).1) (fun y=>(hrow y).2)
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ = C*D*(∫y : ℝ,B y) := integral_const_mul _ _
    _ ≤ C*D*(10*A) := mul_le_mul_of_nonneg_left hBm (by positivity)
    _ = _ := by ring

end DirichletWeylBound.JointFourierJetMass
