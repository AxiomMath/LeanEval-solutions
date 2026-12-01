module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformRadial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortUniformSpatial
open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open RescaledMinusJets ShortDyadicWeight
open scoped ContDiff

/-- The actual short spatial integrand in fixed positive clipped coordinates. -/
def spatial {q : ℕ} (χ : DirichletCharacter ℂ q) (t Y₁ Y₂ X : ℝ) (b : Bool) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ)*(GL2AFEWeight.weight χ 1 t (Y₁*first u)*
    GL2AFEWeight.weight χ 2 t (Y₂*second u)*kernel b t (X*bessel u))

lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y₁ Y₂ X : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (b : Bool) :
    ContDiff ℝ ∞ (spatial χ t Y₁ Y₂ X b) :=
  (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).mul
    (((contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos).mul
      (contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos)).mul
        ((ShortUniformRadial.contDiff_dilate b t hX).comp_contDiff contDiff_bessel
          (fun u => zero_lt_one.trans_le (bessel_lower u))))

lemma radial_comp_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R X t : ℝ),
    1 ≤ R → R⁻¹ ≤ X → X ≤ R → ∀ (b : Bool) (k : ℕ), k ≤ n →
      ∀ u ∈ tsupport DyadicRescale.profile,
        ‖iteratedFDeriv ℝ k (fun u => kernel b t (X*bessel u)) u‖ ≤ C*R^(2*n+1)*(1+|t|)^(n+1) := by
  obtain ⟨C,hC,hb⟩ := ShortUniformRadial.dilated_finite_bound n
  obtain ⟨D,hD,hf⟩ := compact_jet_bound DyadicRescale.compact_profile contDiff_bessel n
  refine ⟨(n.factorial : ℝ)*C*D^n,by positivity,?_⟩
  intro R X t hR hXl hXu b k hk u hu
  have hX : 0 < X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  have h := norm_iteratedFDeriv_comp_le' (f := bessel) (g := fun z => kernel b t (X*z))
    (n := k) (N := ∞) (t := Ioi 0)
    (by rintro _ ⟨v,rfl⟩; exact zero_lt_one.trans_le (bessel_lower v))
    isOpen_Ioi.uniqueDiffOn (ShortUniformRadial.contDiff_dilate b t hX) contDiff_bessel (by simp) u
    (C := C*R^(2*n+1)*(1+|t|)^(n+1)) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (zero_lt_one.trans_le (bessel_lower u))]
      exact hb R X t (bessel u) hR hXl hXu (bessel_lower u) b i (hi.trans hk))
    (fun i hi hin => (hf i (hin.trans hk) u hu).trans (by simpa using pow_le_pow_right₀ hD hi))
  apply h.trans
  calc
    _ = ((k.factorial : ℝ)*C*D^k)*R^(2*n+1)*(1+|t|)^(n+1) := by ring
    _ ≤ _ := by gcongr

/-- Uniform compact bounds; the two arbitrary positive GL₂ scales cost no parameter powers. -/
lemma compact_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (R X t Y₁ Y₂ : ℝ), 1 ≤ R → R⁻¹ ≤ X → X ≤ R → 0 < Y₁ → 0 < Y₂ →
      ∀ (b : Bool) (k : ℕ), k ≤ n → ∀ u ∈ tsupport DyadicRescale.profile,
        ‖iteratedFDeriv ℝ k (spatial χ t Y₁ Y₂ X b) u‖ ≤ C*R^(2*n+1)*(1+|t|)^(n+1) := by
  obtain ⟨C₁,hC₁,hW₁⟩ := weight_comp_bound DyadicRescale.compact_profile contDiff_first first_pos
    (a := 1/4) (by norm_num) (fun u _ => coord_lower 0 u) 1 (by norm_num) n
  obtain ⟨C₂,hC₂,hW₂⟩ := weight_comp_bound DyadicRescale.compact_profile contDiff_second second_pos
    (a := 1/16) (by norm_num) (fun u _ => by
      dsimp [second]
      nlinarith [coord_lower 1 u,coord_lower 2 u,mul_nonneg (sub_nonneg.mpr (coord_lower 1 u)) (sub_nonneg.mpr (coord_lower 2 u))])
    2 (by norm_num) n
  obtain ⟨C₃,hC₃,hB⟩ := radial_comp_bound n
  have hφ : ContDiff ℝ ∞ (fun u => (DyadicRescale.profile u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile
  obtain ⟨D,hD,hφB⟩ := compact_jet_bound DyadicRescale.compact_profile hφ n
  let P := 2^n*C₁*C₂
  let Q := 2^n*P*C₃
  refine ⟨2^n*D*Q,by dsimp [P,Q]; positivity,?_⟩
  intro q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b k hk u hu
  have hX : 0 < X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  have h1 := contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos
  have h2 := contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos
  have h3 : ContDiff ℝ ∞ (fun u : Space => kernel b t (X*bessel u)) :=
    (ShortUniformRadial.contDiff_dilate b t hX).comp_contDiff contDiff_bessel
      (fun u => zero_lt_one.trans_le (bessel_lower u))
  let e := R^(2*n+1)*(1+|t|)^(n+1)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hp (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2AFEWeight.weight χ 1 t (Y₁*first u)*
        GL2AFEWeight.weight χ 2 t (Y₂*second u)) u‖ ≤ P := by
    have h := mul_jet_bound h1 h2 l u hC₁.le hC₂.le (p := 1) (e := 1) le_rfl zero_le_one
      (fun i hi => hW₁ q χ t Y₁ hY₁ i (hi.trans hl) u hu)
      (fun i hi => by simpa using hW₂ q χ t Y₂ hY₂ i (hi.trans hl) u hu)
    simp only [one_pow,mul_one] at h
    exact h.trans (by dsimp [P]; gcongr; norm_num)
  have ha (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2AFEWeight.weight χ 1 t (Y₁*first u)*
        GL2AFEWeight.weight χ 2 t (Y₂*second u)*kernel b t (X*bessel u)) u‖ ≤ Q*e := by
    have h := mul_jet_bound (h1.mul h2) h3 l u (by dsimp [P]; positivity) hC₃.le (p := 1) le_rfl he
      (fun i hi => hp i (hi.trans hl))
      (fun i hi => by simpa only [one_pow,mul_one,mul_assoc,e] using hB R X t hR hXl hXu b i (hi.trans hl) u hu)
    simp only [one_pow,mul_one] at h
    exact h.trans (by dsimp [Q]; gcongr; norm_num)
  have h := mul_jet_bound hφ ((h1.mul h2).mul h3) k u (C := D) (D := Q)
    (by linarith) (by dsimp [Q,P]; positivity) (p := 1) (e := e) le_rfl he (fun i hi => hφB i (hi.trans hk) u hu)
    (fun i hi => by simpa only [one_pow,mul_one] using ha i (hi.trans hk))
  simp only [one_pow,mul_one] at h
  calc
    _ ≤ (2^n*D*Q)*e := h.trans (by gcongr; norm_num)
    _ = (2^n*D*Q)*R^(2*n+1)*(1+|t|)^(n+1) := by dsimp [e]; ring

lemma support_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (t Y₁ Y₂ X : ℝ) (b : Bool) :
    Function.support (spatial χ t Y₁ Y₂ X b) ⊆ tsupport DyadicRescale.profile := by
  intro u hu
  apply subset_closure
  intro hz
  exact hu (by simp only [spatial,hz,Complex.ofReal_zero,zero_mul])

lemma global_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (R X t Y₁ Y₂ : ℝ), 1 ≤ R → R⁻¹ ≤ X → X ≤ R → 0 < Y₁ → 0 < Y₂ →
      ∀ (b : Bool) (u : Space), ‖iteratedFDeriv ℝ k (spatial χ t Y₁ Y₂ X b) u‖ ≤
        C*R^(2*k+1)*(1+|t|)^(k+1) := by
  obtain ⟨C,hC,hb⟩ := compact_bound k
  refine ⟨C,hC,?_⟩
  intro q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b u
  by_cases hu : u ∈ tsupport DyadicRescale.profile
  · exact hb q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b k le_rfl u hu
  · have hz : iteratedFDeriv ℝ k (spatial χ t Y₁ Y₂ X b) u = 0 := by
      by_contra hn
      exact hu ((closure_minimal (support_subset χ t Y₁ Y₂ X b) isClosed_closure)
        (support_iteratedFDeriv_subset k hn))
    rw [hz,norm_zero]
    positivity

end DirichletWeylBound.ShortUniformSpatial
