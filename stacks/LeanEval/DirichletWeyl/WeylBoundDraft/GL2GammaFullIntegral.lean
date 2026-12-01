module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaWeightJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2LargeMellinTail

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex MeasureTheory Set Filter

lemma integral_norm_split_le {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) {A B : ℝ}
    (ha : (∫ v in {v : ℝ | |v| ≤ |t|/4}, ‖f v‖) ≤ A)
    (hb : (∫ v in {v : ℝ | |t|/4 < |v|}, ‖f v‖) ≤ B) :
    (∫ v : ℝ, ‖f v‖) ≤ A+B := by
  have he := integral_add_compl (s := {v : ℝ | |v| ≤ |t|/4}) (isClosed_le continuous_abs continuous_const).measurableSet hf.norm
  have hc : ({v : ℝ | |v| ≤ |t|/4})ᶜ = {v : ℝ | |t|/4 < |v|} := by ext v; simp
  rw [hc] at he
  rw [← he]
  exact add_le_add ha hb

lemma remote_height_absorption (n : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < |t|) :
    (1+|t|)^(-((n : ℝ)-a)) ≤ (1+|t|)^a/|t|^n := by
  have hH : 0 < 1+|t| := by positivity
  rw [show -((n : ℝ)-a) = a + -(n : ℝ) by ring,Real.rpow_add hH,
    Real.rpow_neg hH.le,Real.rpow_natCast,← div_eq_mul_inv]
  gcongr
  linarith

/-- Both central and complementary Mellin regions are combined with the actual integrability proof. -/
lemma full_integral_bound_of_central {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1 ≤ j) (k n : ℕ) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0)
    {t y C D a : ℝ} (ht : 4 ≤ |t|) (hy : 0 < y) (hD : 0 ≤ D)
    (hcentral : (∫ v in {v : ℝ | |v| ≤ |t|/4}, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖) ≤
      C*(1+|t|)^a*y^(-c)/|t|^n)
    (htail : (∫ v in {v : ℝ | |t|/4 < |v|}, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖) ≤
      D*y^(-c)*(1+|t|)^(-((n : ℝ)-a))) :
    (∫ v : ℝ, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖) ≤
      (C+D)*(1+|t|)^a*y^(-c)/|t|^n := by
  have htail' : (∫ v in {v : ℝ | |t|/4 < |v|}, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖) ≤
      D*(1+|t|)^a*y^(-c)/|t|^n := by
    calc
      _ ≤ D*y^(-c)*(1+|t|)^(-((n : ℝ)-a)) := htail
      _ ≤ D*y^(-c)*((1+|t|)^a/|t|^n) :=
        mul_le_mul_of_nonneg_left (remote_height_absorption n a (by linarith)) (by positivity)
      _ = _ := by ring
  exact (integral_norm_split_le (GL2LargeMellinTail.integrable_spectral_jet χ j hj k n hc hc0 hy t)
    t hcentral htail').trans_eq (by ring)

lemma exists_full_negative_integral_bound (n j k : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      (∫ v : ℝ, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (-1/4) v)) t‖) ≤
        C*(1+|t|)^(-(j : ℝ)/4)*y^(1/4 : ℝ)/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_central_negative_integral_bound n j k hj (1/4) (by norm_num) le_rfl
  obtain ⟨D,hD,hd⟩ := GL2LargeMellinTail.exists_large_mellin_tail_bound j hj k n
    (c := -1/4) (by norm_num) (by norm_num) ((n : ℝ)-(-(j : ℝ)/4))
  refine ⟨C+D,by positivity,?_⟩
  intro q χ t y ht hy
  have h := full_integral_bound_of_central χ j hj k n (c := -1/4) (by norm_num) (by norm_num)
    (C := C) (D := D) ht hy hD.le (by simpa [div_eq_mul_inv] using hb q χ t y ht hy) (hd χ t y hy)
  simpa only [neg_div,neg_neg] using h

lemma exists_full_positive_integral_bound (n j k m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      (∫ v : ℝ, ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (2*(m : ℝ)) v)) t‖) ≤
        C*(1+|t|)^(2*j*m)*y^(-(2*(m : ℝ)))/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_central_positive_integral_bound n j k m hj hm
  obtain ⟨D,hD,hd⟩ := GL2LargeMellinTail.exists_positive_large_mellin_tail_bound j hj k n m hm
    ((n : ℝ)-((2*j*m : ℕ) : ℝ))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨C+D,by positivity,?_⟩
  intro q χ t y ht hy
  have h := full_integral_bound_of_central χ j hj k n (c := 2*(m : ℝ))
    (by linarith) (by positivity) ht hy hD.le
    (by simpa only [Real.rpow_natCast] using hb q χ t y ht hy) (hd χ t y hy)
  simpa only [Real.rpow_natCast] using h

end DirichletWeylBound.GL2GammaDerivative
