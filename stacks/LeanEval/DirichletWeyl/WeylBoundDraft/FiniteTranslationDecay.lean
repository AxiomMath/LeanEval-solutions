module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeHorizontalDerivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTranslationDecay
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open scoped ContDiff

/-- Genuine horizontal translation in the actual positive-height coordinate chart. -/
lemma translate_point (r x y : ℝ) (hy : 0<y) :
    r +ᵥ ofComplex (⟨x,y⟩:ℂ)=ofComplex (⟨x+r,y⟩:ℂ) := by
  apply UpperHalfPlane.ext
  simp only [coe_vadd,ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,
    ofComplex_apply_of_im_pos (z := (⟨x+r,y⟩:ℂ)) hy,coe_mk]
  apply Complex.ext <;> simp [add_comm]

lemma translate_coord {F : ℍ → ℂ} (r : ℝ) {z : ℂ} (hz : 0<z.im) :
    coord (fun w => F (r +ᵥ w)) z=coord F (z+r) := by
  change F (r +ᵥ ofComplex z)=F (ofComplex (z+r))
  apply congrArg F
  apply UpperHalfPlane.ext
  simp only [coe_vadd,ofComplex_apply_of_im_pos hz,
    ofComplex_apply_of_im_pos (z := z+r) (by simpa using hz),coe_mk]
  ring

lemma smooth_translate {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (r : ℝ) :
    ContDiffOn ℝ ∞ (coord (fun z => F (r +ᵥ z))) CompactPoincareSeries.upper := by
  have h := hF.comp (contDiff_id.add contDiff_const).contDiffOn
    (show Set.MapsTo (fun z : ℂ => z+r) CompactPoincareSeries.upper CompactPoincareSeries.upper from
      fun z hz => by simpa [CompactPoincareSeries.upper] using hz)
  apply h.congr
  intro z hz
  exact translate_coord r hz

/-- Finite weighted translates, including the actual Gauss twist after its scalar normalization. -/
def value {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ a, w a*F (r a +ᵥ z)

lemma smooth_value {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) :
    ContDiffOn ℝ ∞ (coord (value w r F)) CompactPoincareSeries.upper := by
  change ContDiffOn ℝ ∞ (fun z => ∑ a, w a*coord (fun z => F (r a +ᵥ z)) z) _
  exact ContDiffOn.sum (fun a _ => contDiffOn_const.mul (smooth_translate hF (r a)))

lemma smooth_slice {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) {y : ℝ} (hy : 0<y) :
    ContDiff ℝ ∞ (fun x : ℝ => F (ofComplex (⟨x,y⟩:ℂ))) := by
  have hcurve : ContDiff ℝ ∞ (fun x : ℝ => (⟨x,y⟩:ℂ)) := by
    have h := (show ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) from Complex.ofRealCLM.contDiff).add (contDiff_const (c := Complex.I*y))
    convert h using 1
    funext x
    apply Complex.ext <;> simp
  exact hF.comp_contDiff hcurve (fun x => hy)

/-- Actual horizontal jets of a finite translated sum are the finite sums of shifted original jets. -/
lemma jet {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (n : ℕ) (x y : ℝ) (hy : 0<y) :
    iteratedDeriv n (fun a : ℝ => value w r F (ofComplex (⟨a,y⟩:ℂ))) x=
      ∑ a, w a*iteratedDeriv n (fun b : ℝ => F (ofComplex (⟨b,y⟩:ℂ))) (x+r a) := by
  have he (a : ℝ) : value w r F (ofComplex (⟨a,y⟩:ℂ))=
      ∑ i, w i*F (ofComplex (⟨a+r i,y⟩:ℂ)) := by simp only [value,translate_point _ _ _ hy]
  rw [funext he,iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_const_mul_field]
    exact congrArg (w i*·) (congrFun (iteratedDeriv_comp_add_const n
      (fun b : ℝ => F (ofComplex (⟨b,y⟩:ℂ))) (r i)) x)
  · intro i _
    exact (contDiff_const.mul ((smooth_slice hF hy).comp (contDiff_id.add contDiff_const))).contDiffAt.of_le (by simp)

/-- Uniform original horizontal exponential bounds survive every finite weighted translation. -/
lemma norm_jet {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (n : ℕ) {c C : ℝ}
    (hC : 0<C) (hb : ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => F (ofComplex (⟨a,y⟩:ℂ))) x‖≤C*Real.exp (-c*y)) :
    ∃ B : ℝ, 0<B ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => value w r F (ofComplex (⟨a,y⟩:ℂ))) x‖≤B*Real.exp (-c*y) := by
  let B : ℝ := (∑ a, ‖w a‖)*C+1
  have hsum : 0≤∑ a, ‖w a‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨B,by dsimp [B]; positivity,fun x y hy => ?_⟩
  rw [jet w r hF n x y (by linarith)]
  calc
    _≤∑ a, ‖w a‖*‖iteratedDeriv n (fun b : ℝ => F (ofComplex (⟨b,y⟩:ℂ))) (x+r a)‖ :=
      (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    _≤∑ a, ‖w a‖*(C*Real.exp (-c*y)) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hb (x+r a) y hy) (norm_nonneg _))
    _≤B*Real.exp (-c*y) := by
      rw [←Finset.sum_mul]
      dsimp [B]
      nlinarith [Real.exp_pos (-c*y)]

end DirichletWeylBound.FiniteTranslationDecay
