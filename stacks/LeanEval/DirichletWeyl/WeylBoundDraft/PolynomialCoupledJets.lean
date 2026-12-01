module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonDomination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialCoupledJets

open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open scoped ContDiff

/-- Polynomial spectral growth of every finite family of spatial derivatives. -/
def JetsOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (f : ℝ → E → F) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
    ∀ k ≤ n, ∀ t x, x ∈ K → ‖iteratedFDeriv ℝ k (f t) x‖ ≤ C*(1+|t|)^N

lemma of_each {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : ℝ → E → F}
    (h : ∀ k : ℕ, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
      ∀ t x, x ∈ K → ‖iteratedFDeriv ℝ k (f t) x‖ ≤ C*(1+|t|)^N) : JetsOn K f := by
  choose C N hC hb using h
  intro n
  refine ⟨∑ k ∈ Finset.range (n+1), C k, ∑ k ∈ Finset.range (n+1), N k,
    Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro k hk t x hx
  apply (hb k t x hx).trans
  have hm : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  exact mul_le_mul (Finset.single_le_sum (fun i _ => hC i) hm)
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm))
    (by positivity) (Finset.sum_nonneg (fun i _ => hC i))

lemma fixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ ∞ f) : JetsOn K (fun _ => f) := by
  intro n
  obtain ⟨C,hC,hb⟩ := compact_jet_bound hK hf n
  refine ⟨C,0,by linarith,?_⟩
  simpa using fun k hk (_ : ℝ) x hx => hb k hk x hx

lemma mul {K : Set Space} {f g : ℝ → Space → ℂ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hfb : JetsOn K f) (hgb : JetsOn K g) : JetsOn K (fun t x => f t x*g t x) := by
  intro n
  obtain ⟨C,A,hC,hfB⟩ := hfb n
  obtain ⟨D,B,hD,hgB⟩ := hgb n
  refine ⟨2^n*C*D,A+B,by positivity,?_⟩
  intro k hk t x hx
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i (f t) x‖*‖iteratedFDeriv ℝ (k-i) (g t) x‖ :=
      norm_iteratedFDeriv_mul_le (hf t) (hg t) x (by simp)
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(C*(1+|t|)^A)*(D*(1+|t|)^B) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact hfB i (by have := Finset.mem_range.mp hi; omega) t x hx
      · exact hgB (k-i) (by omega) t x hx
    _ = 2^k*C*D*(1+|t|)^(A+B) := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      have hs : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hs,pow_add]
      ring
    _ ≤ _ := by gcongr; norm_num

lemma comp {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) {g : ℝ → ℝ → ℂ}
    (hg : ∀ t, ContDiffOn ℝ ∞ (g t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) g) : JetsOn K (fun t x => g t (f x)) := by
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn he hf.continuous.continuousOn
    intro n
    obtain ⟨C,A,hC,hgB⟩ := hb (f z) (hpos z) n
    obtain ⟨D,hD,hfB⟩ := compact_jet_bound hK hf n
    refine ⟨(n.factorial : ℝ)*C*D^n,A,by positivity,?_⟩
    intro k hk t x hx
    have hcomp := norm_iteratedFDeriv_comp_le'
      (f := f) (g := g t) (n := k) (N := ∞) (t := Ioi 0)
      (by rintro _ ⟨y,rfl⟩; exact hpos y) isOpen_Ioi.uniqueDiffOn (hg t) hf (by simp) x
      (C := C*(1+|t|)^A) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos x)]
        exact hgB i (hi.trans hk) t (f x) (hmin hx))
      (fun i hi hin => (hfB i (hin.trans hk) x hx).trans
        (by simpa using (pow_le_pow_right₀ hD hi)))
    apply hcomp.trans
    change (k.factorial : ℝ)*(C*(1+|t|)^A)*D^k ≤ _
    calc
      _ = (k.factorial : ℝ)*C*D^k*(1+|t|)^A := by ring
      _ ≤ _ := by gcongr
  · intro n
    exact ⟨0,0,le_rfl,fun k hk t x hx => False.elim (he ⟨x,hx⟩)⟩

lemma weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    {a : ℝ} (ha : 0 < a) : JetsOn (Ici a) (GL2AFEWeight.weight χ j) := by
  apply of_each
  intro k
  obtain ⟨C,hC,hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay j hj k 1 (by norm_num)
  refine ⟨C/a^k,0,by positivity,?_⟩
  intro t y hy
  change a ≤ y at hy
  have hy0 := ha.trans_le hy
  have hr : (1+y/(1+|t|)^j)^(-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by
      have : 0 ≤ y/(1+|t|)^j := by positivity
      linarith) (by norm_num)
  have h := (hb q χ t y hy0).trans (by simpa using mul_le_mul_of_nonneg_left hr hC.le)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [pow_zero,mul_one]
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  calc
    _ = a^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by ring
    _ ≤ y^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by gcongr
    _ ≤ C := h

lemma plus {a : ℝ} (ha : 0 < a) : JetsOn (Ici a) plusKernel := by
  apply of_each
  intro k
  refine ⟨2^(k+1)*BesselTransformSmooth.jDerivativeConstant a k,k,
    mul_nonneg (by positivity) (BesselTransformSmooth.jDerivativeConstant_nonneg ha k),?_⟩
  intro t x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv k (fun x => BesselJ.J (2*I*(t : ℂ)) x/(Real.cosh (Real.pi*t) : ℂ)) x‖ ≤ _
  rw [iteratedDeriv_div_const,show 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) by push_cast; ring]
  exact BesselTransformSmooth.norm_iteratedDeriv_J_div_cosh_le t k ha hx

/-- The actual imaginary-order decay cancels the hyperbolic factor for every radial jet. -/
lemma minus {a : ℝ} (ha : 0 < a) : JetsOn (Ici a) minusKernel := by
  apply of_each
  intro k
  let C := BesselMinusSmooth.kDerivativeConstant a k
  have hC : 0 ≤ C := (BesselMinusSmooth.kDerivativeConstant_pos ha k).le
  refine ⟨C*2^(k+1),k+1,by positivity,?_⟩
  intro t x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv k (fun x => BesselK.K (2*I*(t : ℂ)) x*(Real.sinh (Real.pi*t) : ℂ)) x‖ ≤ _
  rw [iteratedDeriv_mul_const_field,show 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (C*(1+|2*t|)^(k+1)*Real.exp (-Real.pi*|2*t|/2))*Real.exp (Real.pi*|t|) :=
      mul_le_mul (BesselMinusSmooth.norm_iteratedDeriv_K_imaginary_abs_le (2*t) k ha hx)
        (by simpa only [abs_mul,abs_of_pos Real.pi_pos] using abs_sinh_le_exp (Real.pi*t))
        (abs_nonneg _) (by positivity)
    _ = C*(1+2*|t|)^(k+1) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2),mul_assoc,← Real.exp_add]
      rw [show -Real.pi*(2*|t|)/2+Real.pi*|t|=0 by ring,Real.exp_zero,mul_one]
    _ ≤ C*(2*(1+|t|))^(k+1) := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

end DirichletWeylBound.PolynomialCoupledJets
