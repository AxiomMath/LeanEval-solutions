module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalDyadicSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalWindowPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualNaturalWindow
open Complex PrimalPositiveLattice UncutPrimalTerms WeightedNaturalDecay
open NaturalAdmissibleScales NaturalDyadicSeries

/-- Uniform rejected-window saving with the actual dyadic partition retained pointwise. -/
theorem exists_rejected_majorant (L : ℕ) {η : ℝ} (hη : 0<η) (B : ℝ) : ∃D : ℝ,0<D ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤q → 1≤T → T≤q → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀w : RefinedIndex,
    ‖rejected q T η (term (r:=r) χ T false) w‖+‖rejected q T η (term (r:=r) χ T true) w‖≤
      D*(q:ℝ)^(-B)*majorant w := by
  obtain ⟨A,hA⟩ := NaturalWindowPowers.exists_order hη (L+27) B
  obtain ⟨D,hD,hDb⟩ := WeightedNaturalDecay.exists_squared_weight A L
  refine ⟨D*4^A,by positivity,?_⟩
  intro q r _ _ χ T hq hT hTq hc w
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by linarith
  have hT0 : 0<T := by linarith
  have hd : (0:ℝ)<w.1.1 := by positivity
  have hval := value_nonneg w.1 w.2
  have hW := (weight_pos w.1).le
  have hW2 : PrimalPositiveLattice.weight w.1^2≤PrimalPositiveLattice.weight w.1 := by
    nlinarith [weight_le_one w.1]
  unfold rejected
  split_ifs with hgood
  · simp only [norm_zero,add_zero]
    exact mul_nonneg (by positivity) (majorant_nonneg w)
  · by_cases hzero : value w.1 w.2=0
    · simp only [refined,hzero,Complex.ofReal_zero,zero_mul,norm_zero,add_zero,majorant]
      simp only [mul_zero,le_refl]
    have hextra := extra_lower_of_bad A hT0 hd η w.2 w.1.2 hzero hgood
    have hraw : ‖term (r:=r) χ T false w.1‖+‖term (r:=r) χ T true w.1‖≤
        D*(q:ℝ)^(L+27)*PrimalPositiveLattice.weight w.1^2/((q:ℝ)^η/4)^A := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left hextra (by positivity)).trans
        (hDb q r χ T hq hT hTq hc w.1)
    have hsave := NaturalWindowPowers.saving hq1 hA
    simp only [refined,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hval]
    calc
      _ = value w.1 w.2*(‖term (r:=r) χ T false w.1‖+‖term (r:=r) χ T true w.1‖) := by ring
      _ ≤ value w.1 w.2*(D*(q:ℝ)^(L+27)*PrimalPositiveLattice.weight w.1^2/((q:ℝ)^η/4)^A) :=
        mul_le_mul_of_nonneg_left hraw hval
      _ = D*((q:ℝ)^(L+27)/((q:ℝ)^η/4)^A)*(value w.1 w.2*PrimalPositiveLattice.weight w.1^2) := by ring
      _ ≤ D*(4^A*(q:ℝ)^(-B))*(value w.1 w.2*PrimalPositiveLattice.weight w.1) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsave hD.le
        · exact mul_le_mul_of_nonneg_left hW2 hval
        · positivity
        · positivity
      _ = _ := by unfold majorant;ring

/-- Every original sign and all its genuine good/bad dyadic refinements are absolutely summable. -/
lemma absolute_series (L : ℕ) (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hc : ((q*r:ℕ):ℝ)≤(q:ℝ)^L) (b : Bool) :
    Summable (fun v => ‖term (r:=r) χ T b v‖) ∧
    Summable (fun w => ‖refined (term (r:=r) χ T b) w‖) ∧
    Summable (fun w => ‖kept q T η (term (r:=r) χ T b) w‖) ∧
    Summable (fun w => ‖rejected q T η (term (r:=r) χ T b) w‖) := by
  obtain ⟨D,hD,hDb⟩ := UncutPrimalDecay.exists_squared_weight L
  have hb : ∀v,‖term (r:=r) χ T b v‖≤D*(q:ℝ)^(L+27)*PrimalPositiveLattice.weight v^2 :=
    fun v => (ActualPrimalDTruncation.norm_term_le_pair χ T b v).trans (hDb q r χ T hq hT hTq hc v)
  have hs := PrimalPositiveLattice.summable_norm (by positivity : 0≤D*(q:ℝ)^(L+27)) hb
  exact ⟨hs,summable_norm_refined hs,summable_norm_kept hs q T η,summable_norm_rejected hs q T η⟩

/-- The honest sum of separate original-sign masses over ALL d, bad scales, and positive primal
points has arbitrary q-saving. The exact original minus good-dyadic identity is part of the result. -/
theorem exists_truncation (L : ℕ) {η : ℝ} (hη : 0<η) (B : ℝ) : ∃K : ℝ,0<K ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤q → 1≤T → T≤q → ((q*r:ℕ):ℝ)≤(q:ℝ)^L →
    (∀b : Bool,Summable (fun v => ‖term (r:=r) χ T b v‖) ∧
      Summable (fun w => ‖refined (term (r:=r) χ T b) w‖) ∧
      Summable (fun w => ‖kept q T η (term (r:=r) χ T b) w‖) ∧
      Summable (fun w => ‖rejected q T η (term (r:=r) χ T b) w‖) ∧
      (∑'v,term (r:=r) χ T b v)-(∑'w,kept q T η (term (r:=r) χ T b) w)=
        ∑'w,rejected q T η (term (r:=r) χ T b) w) ∧
    Summable (fun w => ‖rejected q T η (term (r:=r) χ T false) w‖+
      ‖rejected q T η (term (r:=r) χ T true) w‖) ∧
    (∑'w,(‖rejected q T η (term (r:=r) χ T false) w‖+
      ‖rejected q T η (term (r:=r) χ T true) w‖))≤K*(q:ℝ)^(-B) ∧
    ‖(∑'v,(term (r:=r) χ T false v+term (r:=r) χ T true v))-
      (∑'w,(kept q T η (term (r:=r) χ T false) w+kept q T η (term (r:=r) χ T true) w))‖≤
      K*(q:ℝ)^(-B) := by
  obtain ⟨D,hD,hDb⟩ := exists_rejected_majorant L hη B
  let W := ∑'w,majorant w
  have hW : 0≤W := tsum_nonneg majorant_nonneg
  refine ⟨D*(W+1),by positivity,?_⟩
  intro q r _ _ χ T hq hT hTq hc
  have habs := absolute_series L q r χ T η hq hT hTq hc
  have hs := (habs false).2.2.2.add (habs true).2.2.2
  have hb : (∑'w,(‖rejected q T η (term (r:=r) χ T false) w‖+
      ‖rejected q T η (term (r:=r) χ T true) w‖))≤D*(W+1)*(q:ℝ)^(-B) := by
    calc
      _ ≤ ∑'w,D*(q:ℝ)^(-B)*majorant w := hs.tsum_le_tsum (hDb q r χ T hq hT hTq hc)
        (summable_majorant.mul_left _)
      _ = D*(q:ℝ)^(-B)*W := summable_majorant.tsum_mul_left _
      _ ≤ _ := by dsimp [W];nlinarith [Real.rpow_nonneg (show (0:ℝ)≤q by positivity) (-B)]
  refine ⟨fun b => ⟨(habs b).1,(habs b).2.1,(habs b).2.2.1,(habs b).2.2.2,
    difference_eq_rejected (habs b).1 q T η⟩,hs,hb,?_⟩
  rw [(habs false).1.of_norm.tsum_add (habs true).1.of_norm,
    (habs false).2.2.1.of_norm.tsum_add (habs true).2.2.1.of_norm]
  have he : (∑'v,term (r:=r) χ T false v)+(∑'v,term (r:=r) χ T true v)-
      ((∑'w,kept q T η (term (r:=r) χ T false) w)+(∑'w,kept q T η (term (r:=r) χ T true) w))=
      ((∑'v,term (r:=r) χ T false v)-(∑'w,kept q T η (term (r:=r) χ T false) w))+
      ((∑'v,term (r:=r) χ T true v)-(∑'w,kept q T η (term (r:=r) χ T true) w)) := by ring
  rw [he,difference_eq_rejected (habs false).1,difference_eq_rejected (habs true).1]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_tsum_le_tsum_norm (habs false).2.2.2)
    (norm_tsum_le_tsum_norm (habs true).2.2.2)).trans
  rwa [← (habs false).2.2.2.tsum_add (habs true).2.2.2]

end DirichletWeylBound.ActualNaturalWindow
