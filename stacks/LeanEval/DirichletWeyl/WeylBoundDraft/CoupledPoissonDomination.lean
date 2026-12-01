module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightFullDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselTransformSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselMinusSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianIntegrability
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPoissonDomination

open Complex MeasureTheory Set Filter CoupledPoissonWeight
open KloostermanPoisson MultidimensionalPoisson
open scoped Topology ContDiff

/-- Pointwise measurable smooth families have measurable derivative operators in finite dimension. -/
theorem stronglyMeasurable_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Space → E) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    (hd : ∀ t, Differentiable ℝ (F t)) (x : Space) :
    StronglyMeasurable (fun t => fderiv ℝ (F t) x) := by
  have hv (v : Space) : StronglyMeasurable (fun t => fderiv ℝ (F t) x v) := by
    apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
      (f := fun n t => (n : ℝ) • (F t (x + (n : ℝ)⁻¹ • v) - F t x))
    · intro n
      exact (hm _ |>.sub (hm _)).const_smul _
    · rw [tendsto_pi_nhds]
      intro t
      exact ((hd t x).hasFDerivAt.lim_real v).comp tendsto_natCast_atTop_atTop
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (L : Space →L[ℝ] E) : L = ∑ i : Fin 3,
      ContinuousLinearMap.smulRightL ℝ Space E
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) (L (b i)) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    change L v = ∑ i, v i • L (b i)
    calc
      L v = L (∑ i, v i • b i) := congrArg L (b.sum_repr v).symm
      _ = _ := by simp
  have hs : StronglyMeasurable (fun t => ∑ i : Fin 3,
      ContinuousLinearMap.smulRightL ℝ Space E
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) (fderiv ℝ (F t) x (b i))) := by
    convert Finset.stronglyMeasurable_sum Finset.univ
      (fun i _ => (ContinuousLinearMap.smulRightL ℝ Space E
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i)).continuous.comp_stronglyMeasurable (hv (b i))) using 1
    funext t
    simp
  convert hs using 1
  funext t
  exact he _

/-- All spatial derivative jets are measurable without any derivative-measurability assumption. -/
theorem stronglyMeasurable_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Space → E) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    (hd : ∀ t, ContDiff ℝ ∞ (F t)) (k : ℕ) (x : Space) :
    StronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x) := by
  induction k generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Space E).symm.continuous.comp_stronglyMeasurable (hm x)
  | succ k ih =>
    have hf := stronglyMeasurable_fderiv (fun t => iteratedFDeriv ℝ k (F t)) ih
      (fun t => (show ContDiff ℝ ∞ (iteratedFDeriv ℝ k (F t)) from
        (hd t).iteratedFDeriv_right (by simp)).differentiable (by simp)) x
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space) E).symm.continuous.comp_stronglyMeasurable hf

/-- Smooth clipping preserves y at y≥a and stays uniformly positive everywhere. -/
def positiveClip (a y : ℝ) : ℝ :=
  a + Real.smoothTransition (2*y/a-1) * (y-a)

theorem contDiff_positiveClip (a : ℝ) : ContDiff ℝ ∞ (positiveClip a) := by
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).div_const a |>.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))

theorem positiveClip_eq {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) : positiveClip a y = y := by
  have h : 1 ≤ 2*y/a-1 := by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  simp only [positiveClip, Real.smoothTransition.one_of_one_le h]
  ring

theorem positiveClip_lower {a : ℝ} (ha : 0 < a) (y : ℝ) : a/2 ≤ positiveClip a y := by
  by_cases hy : y ≤ a/2
  · have h : 2*y/a-1 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ ha]; linarith
    simp only [positiveClip, Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    linarith
  · have hy' : a/2 ≤ y := by linarith
    have h0 := Real.smoothTransition.nonneg (2*y/a-1)
    have h1 := Real.smoothTransition.le_one (2*y/a-1)
    unfold positiveClip
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hy'), mul_nonneg (sub_nonneg.mpr h1) (le_of_lt ha)]

/-- Coarse exponential control of all finite sets of spatial jets on a compact set. -/
def ExpJetsOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (f : ℝ → E → F) : Prop :=
  ∀ n : ℕ, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
    ∀ k ≤ n, ∀ t x, x ∈ K → ‖iteratedFDeriv ℝ k (f t) x‖ ≤ C * Real.exp (A*|t|)

/-- Compactness bounds every finite family of derivatives of a fixed smooth map. -/
theorem compact_jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hs : Continuous (fun x => ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k f x‖) := by
    apply continuous_finsetSum
    intro k _
    exact (hf.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro k hk x hx
  have hsum : ‖iteratedFDeriv ℝ k f x‖ ≤ ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i f x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  exact hsum.trans ((le_abs_self _).trans ((hC x hx).trans (le_max_right _ _)))

/-- Finite aggregation of separately bounded derivative orders. -/
theorem expJetsOn_of_each {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : ℝ → E → F}
    (h : ∀ k : ℕ, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ t x, x ∈ K → ‖iteratedFDeriv ℝ k (f t) x‖ ≤ C * Real.exp (A*|t|)) :
    ExpJetsOn K f := by
  choose C A hC hA hb using h
  intro n
  refine ⟨∑ k ∈ Finset.range (n+1), C k, ∑ k ∈ Finset.range (n+1), A k,
    Finset.sum_nonneg (fun i _ => hC i), Finset.sum_nonneg (fun i _ => hA i), ?_⟩
  intro k hk t x hx
  apply (hb k t x hx).trans
  have hkC := Finset.single_le_sum (f := C) (fun i _ => hC i)
    (show k ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  have hkA := Finset.single_le_sum (f := A) (fun i _ => hA i)
    (show k ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  exact mul_le_mul hkC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkA (abs_nonneg t)))
    (Real.exp_pos _).le (Finset.sum_nonneg (fun i _ => hC i))

theorem expJetsOn_fixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ ∞ f) : ExpJetsOn K (fun _ => f) := by
  intro n
  obtain ⟨C,hC,hb⟩ := compact_jet_bound hK hf n
  refine ⟨C,0,by linarith,le_rfl,?_⟩
  simpa using fun k hk (_ : ℝ) x hx => hb k hk x hx

/-- Leibniz's formula propagates coarse exponential derivative envelopes. -/
theorem expJetsOn_mul {K : Set Space} {f g : ℝ → Space → ℂ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hfb : ExpJetsOn K f) (hgb : ExpJetsOn K g) :
    ExpJetsOn K (fun t x => f t x * g t x) := by
  intro n
  obtain ⟨C,A,hC,hA,hfB⟩ := hfb n
  obtain ⟨D,B,hD,hB,hgB⟩ := hgb n
  refine ⟨2^n*C*D,A+B,by positivity,by positivity,?_⟩
  intro k hk t x hx
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (k-i) (g t) x‖ :=
      norm_iteratedFDeriv_mul_le (hf t) (hg t) x (by simp)
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
        (C*Real.exp (A*|t|)) * (D*Real.exp (B*|t|)) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact hfB i (by have := Finset.mem_range.mp hi; omega) t x hx
      · exact hgB (k-i) (by omega) t x hx
    _ = 2^k*C*D*Real.exp ((A+B)*|t|) := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      have hs : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hs, add_mul, Real.exp_add]
      ring
    _ ≤ _ := by gcongr; norm_num

/-- A fixed positive smooth change of variable preserves these compact derivative bounds. -/
theorem expJetsOn_comp {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) {g : ℝ → ℝ → ℂ}
    (hg : ∀ t, ContDiffOn ℝ ∞ (g t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) g) :
    ExpJetsOn K (fun t x => g t (f x)) := by
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn he hf.continuous.continuousOn
    intro n
    obtain ⟨C,A,hC,hA,hgB⟩ := hb (f z) (hpos z) n
    obtain ⟨D,hD,hfB⟩ := compact_jet_bound hK hf n
    refine ⟨(n.factorial : ℝ)*C*D^n,A,by positivity,hA,?_⟩
    intro k hk t x hx
    have hcomp := norm_iteratedFDeriv_comp_le'
      (f := f) (g := g t) (n := k) (N := ∞) (t := Ioi 0)
      (by rintro _ ⟨y,rfl⟩; exact hpos y) isOpen_Ioi.uniqueDiffOn (hg t) hf (by simp) x
      (C := C*Real.exp (A*|t|)) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos x)]
        exact hgB i (hi.trans hk) t (f x) (hmin hx))
      (fun i hi hin => (hfB i (hin.trans hk) x hx).trans
        (by simpa using (pow_le_pow_right₀ hD hi)))
    apply hcomp.trans
    change (k.factorial : ℝ) * (C * Real.exp (A * |t|)) * D ^ k ≤ _
    calc
      _ = (k.factorial : ℝ)*C*D^k*Real.exp (A*|t|) := by ring
      _ ≤ _ := by gcongr
  · intro n
    exact ⟨0,0,le_rfl,le_rfl,fun k hk t x hx => False.elim (he ⟨x,hx⟩)⟩

/-- The existing actual GL2 full derivative theorem gives height-independent bounds away from zero. -/
theorem expJetsOn_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    {a : ℝ} (ha : 0 < a) : ExpJetsOn (Ici a) (GL2AFEWeight.weight χ j) := by
  apply expJetsOn_of_each
  intro k
  obtain ⟨C,hC,hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay j hj k 1 (by norm_num)
  refine ⟨C/a^k,0,by positivity,le_rfl,?_⟩
  intro t y hy
  change a ≤ y at hy
  have hy0 := ha.trans_le hy
  have hr : (1+y/(1+|t|)^j) ^ (-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by
      have : 0 ≤ y/(1+|t|)^j := by positivity
      linarith) (by norm_num)
  have h := (hb q χ t y hy0).trans (by simpa using mul_le_mul_of_nonneg_left hr hC.le)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [zero_mul,Real.exp_zero,mul_one]
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  calc
    _ = a^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by ring
    _ ≤ y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by gcongr
    _ ≤ C := h

lemma polynomial_le_exp (k : ℕ) (t : ℝ) : (1+|t|)^k ≤ Real.exp ((k : ℝ)*|t|) := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t|)
    (by simpa [add_comm] using Real.add_one_le_exp |t|) k
  simpa only [← Real.exp_nat_mul] using h

/-- Actual plus kernel derivatives have coarse exponential envelopes on every positive half-line. -/
theorem expJetsOn_plusKernel {a : ℝ} (ha : 0 < a) : ExpJetsOn (Ici a) plusKernel := by
  apply expJetsOn_of_each
  intro k
  let C := 2^(k+1)*BesselTransformSmooth.jDerivativeConstant a k
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (BesselTransformSmooth.jDerivativeConstant_nonneg ha k)
  refine ⟨C,k,hC,by positivity,?_⟩
  intro t x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  change ‖iteratedDeriv k (fun x => BesselJ.J (2*I*(t : ℂ)) x /
    (Real.cosh (Real.pi*t) : ℂ)) x‖ ≤ _
  rw [iteratedDeriv_div_const,he]
  exact (BesselTransformSmooth.norm_iteratedDeriv_J_div_cosh_le t k ha hx).trans
    (mul_le_mul_of_nonneg_left (polynomial_le_exp k t) hC)

/-- The actual plus kernel is measurable in the spectral parameter at each positive argument. -/
theorem measurable_plusKernel {x : ℝ} (hx : 0 < x) : Measurable (fun t => plusKernel t x) := by
  have h := (BesselTransformSmooth.continuous_iteratedDeriv_J_imaginary 0 hx).comp
    (show Continuous (fun t : ℝ => 2*t) by fun_prop)
  change Continuous (fun t : ℝ => BesselJ.J (I*((2*t : ℝ) : ℂ)) x) at h
  have he (t : ℝ) : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  have hc : Continuous (fun t : ℝ => BesselJ.J (2*I*(t : ℂ)) x) := by
    simpa only [Function.comp_apply,iteratedDeriv_zero,he] using h
  exact hc.measurable.div (by fun_prop)

/-- A globally positive smooth point agrees with the original point throughout the cutoff box. -/
def positivePoint (N : Fin 3 → ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => positiveClip (N i) (x i))

theorem contDiff_positivePoint (N : Fin 3 → ℝ) : ContDiff ℝ ∞ (positivePoint N) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (contDiff_positiveClip (N i)).comp (contDiff_coordinate i)

theorem positivePoint_pos {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (x : Space) :
    positivePoint N x ∈ positive := by
  intro i
  exact (show 0 < N i/2 from div_pos (hN i) (by norm_num)).trans_le (positiveClip_lower (hN i) (x i))

theorem positivePoint_eq {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) {x : Space} (hx : x ∈ box N) :
    positivePoint N x = x := by
  ext i
  exact positiveClip_eq (hN i) (hx i).1

/-- Smooth positive replacement of the first actual Mellin variable. -/
theorem contDiff_extended_first (q : ℕ) (N : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun x => firstVariable q (positivePoint N x)) :=
  (contDiff_firstVariable q).comp (contDiff_positivePoint N)

theorem contDiff_extended_second (q : ℕ) (d : ℝ) (N : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun x => secondVariable q d (positivePoint N x)) :=
  (contDiff_secondVariable q d).comp (contDiff_positivePoint N)

theorem contDiff_extended_bessel (c : ℝ) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    ContDiff ℝ ∞ (fun x => besselArgument c (positivePoint N x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_besselArgument c (positivePoint_pos hN x)).comp x
    (contDiff_positivePoint N).contDiffAt

lemma abs_sinh_le_exp (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  rw [Real.sinh_eq,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_sub (Real.exp u) (Real.exp (-u))
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at h
  have h1 := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

/-- Actual minus kernel derivatives are controlled before Gaussian spectral damping. -/
theorem expJetsOn_minusKernel {a : ℝ} (ha : 0 < a) : ExpJetsOn (Ici a) minusKernel := by
  apply expJetsOn_of_each
  intro k
  let C := ((k.factorial : ℝ)*(2/a)^k)*BesselKOrderDecay.zeroOrder (a/2)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (BesselKOrderDecay.zeroOrder_nonneg _)
  refine ⟨C,Real.pi,hC,Real.pi_pos.le,?_⟩
  intro t x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv k (fun x => BesselK.K (2*I*(t : ℂ)) x *
    (Real.sinh (Real.pi*t) : ℂ)) x‖ ≤ _
  have he : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  rw [iteratedDeriv_mul_const_field,he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (BesselMinusSmooth.norm_iteratedDeriv_K_imaginary_uniform (2*t) k ha hx)
    (by simpa only [abs_mul,abs_of_pos Real.pi_pos] using abs_sinh_le_exp (Real.pi*t))
    (abs_nonneg _) hC

theorem measurable_minusKernel {x : ℝ} (hx : 0 < x) : Measurable (fun t => minusKernel t x) := by
  have h := (BesselMinusSmooth.continuous_iteratedDeriv_K_imaginary 0 hx).comp
    (show Continuous (fun t : ℝ => 2*t) by fun_prop)
  change Continuous (fun t : ℝ => BesselK.K (I*((2*t : ℝ) : ℂ)) x) at h
  have he (t : ℝ) : 2*I*(t : ℂ) = I*((2*t : ℝ) : ℂ) := by push_cast; ring
  have hc : Continuous (fun t : ℝ => BesselK.K (2*I*(t : ℂ)) x) := by
    simpa only [Function.comp_apply,iteratedDeriv_zero,he] using h
  exact hc.measurable.mul (by fun_prop)

/-- The genuine spatial weight agrees globally with a product of positive smooth extensions. -/
theorem spatialWeight_eq_extended {q : ℕ} (χ : DirichletCharacter ℂ q) (t d c : ℝ)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℂ) :
    spatialWeight χ t d c N B = fun x => (cutoff N x : ℂ) *
      (GL2AFEWeight.weight χ 1 t (firstVariable q (positivePoint N x)) *
       GL2AFEWeight.weight χ 2 t (secondVariable q d (positivePoint N x)) *
       B (besselArgument c (positivePoint N x))) := by
  funext x
  by_cases hx : cutoff N x = 0
  · simp only [spatialWeight,hx,Complex.ofReal_zero,zero_mul]
  · have he := positivePoint_eq hN (cutoff_support_subset hN hx)
    simp only [he,spatialWeight,amplitude,afePair]

/-- The actual coupled GL2/Bessel product has uniform compact exponential jet bounds. -/
theorem expJetsOn_spatialWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ExpJetsOn (box N) (fun t => spatialWeight χ t d c N (B t)) := by
  let f1 := fun x => firstVariable q (positivePoint N x)
  let f2 := fun x => secondVariable q d (positivePoint N x)
  let f3 := fun x => besselArgument c (positivePoint N x)
  have hs1 := contDiff_extended_first q N
  have hs2 := contDiff_extended_second q d N
  have hs3 := contDiff_extended_bessel c hN
  have hp1 : ∀ x, 0 < f1 x := fun x => firstVariable_pos (positivePoint_pos hN x)
  have hp2 : ∀ x, 0 < f2 x := fun x => secondVariable_pos hd (positivePoint_pos hN x)
  have hp3 : ∀ x, 0 < f3 x := fun x => besselArgument_pos hc (positivePoint_pos hN x)
  have hv1 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 1 t (f1 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff hs1 hp1
  have hv2 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 2 t (f2 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff hs2 hp2
  have hv3 (t : ℝ) : ContDiff ℝ ∞ (fun x => B t (f3 x)) :=
    (hB t).comp_contDiff hs3 hp3
  have hb1 := expJetsOn_comp (isCompact_box N) hs1 hp1
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 1 (by norm_num) ha)
  have hb2 := expJetsOn_comp (isCompact_box N) hs2 hp2
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t)
    (fun a ha => expJetsOn_weight χ 2 (by norm_num) ha)
  have hb3 := expJetsOn_comp (isCompact_box N) hs3 hp3 hB hb
  have hsC : ContDiff ℝ ∞ (fun x => (cutoff N x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cutoff N)
  have hh := expJetsOn_mul (fun _ => hsC) (fun t => (hv1 t |>.mul (hv2 t)).mul (hv3 t))
    (expJetsOn_fixed (isCompact_box N) hsC)
    (expJetsOn_mul (fun t => (hv1 t).mul (hv2 t)) hv3
      (expJetsOn_mul hv1 hv2 hb1 hb2) hb3)
  simpa only [spatialWeight_eq_extended χ _ d c hN,f1,f2,f3] using hh

/-- Every spatial derivative vanishes away from the single compact cutoff box. -/
theorem iteratedFDeriv_spatialWeight_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t d c : ℝ) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℂ)
    (k : ℕ) {x : Space} (hx : x ∉ box N) :
    iteratedFDeriv ℝ k (spatialWeight χ t d c N B) x = 0 := by
  have hs : Function.support (spatialWeight χ t d c N B) ⊆ box N := by
    intro y hy
    apply cutoff_support_subset hN
    intro he
    apply hy
    simp only [spatialWeight,he,Complex.ofReal_zero,zero_mul]
  have ht : tsupport (spatialWeight χ t d c N B) ⊆ box N :=
    closure_minimal hs (isCompact_box N).isClosed
  by_contra he
  exact hx (ht (support_iteratedFDeriv_subset k he))

theorem expJetsOn_spatialWeight_univ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    ExpJetsOn univ (fun t => spatialWeight χ t d c N (B t)) := by
  intro n
  obtain ⟨C,A,hC,hA,hh⟩ := expJetsOn_spatialWeight χ hd hc hN B hB hb n
  refine ⟨C,A,hC,hA,?_⟩
  intro k hk t x _
  by_cases hx : x ∈ box N
  · exact hh k hk t x hx
  · rw [iteratedFDeriv_spatialWeight_eq_zero χ t d c hN (B t) k hx,norm_zero]
    positivity

/-- Actual parameter measurability of the coupled weight; no derivative premise is used. -/
theorem measurable_spatialWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x)) (x : Space) :
    Measurable (fun t => spatialWeight χ t d c N (B t) x) := by
  simp only [spatialWeight_eq_extended χ _ d c hN]
  exact measurable_const.mul (((DiagonalMoment.measurable_weight χ 1
    (firstVariable_pos (positivePoint_pos hN x))).mul (DiagonalMoment.measurable_weight χ 2
      (secondVariable_pos hd (positivePoint_pos hN x)))).mul
        (hm _ (besselArgument_pos hc (positivePoint_pos hN x))))

/-- Gaussian damping absorbs every coarse exponential envelope at fixed positive T. -/
theorem integrable_spectral_envelope {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) :
    Integrable (fun t : ℝ => |spectralFactor T t| * Real.exp (A*|t|)) := by
  let F : ℝ → ℝ := fun t => (|t| *(t^2+1/4)/T^2)*Real.exp (A*|t|)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hb (t : ℝ) : ‖F t‖ ≤ (1/T^2)*Real.exp ((A+3)*|t|) := by
    have hp : |t| *(t^2+1/4) ≤ (1+|t|)^3 := by
      calc
        _ ≤ (1+|t|)*(1+|t|)^2 := by
          gcongr
          · linarith [abs_nonneg t]
          · nlinarith [sq_abs t,abs_nonneg t]
        _ = _ := by ring
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    calc
      F t ≤ ((1+|t|)^3/T^2)*Real.exp (A*|t|) := by dsimp [F]; gcongr
      _ ≤ (Real.exp ((3 : ℝ)*|t|)/T^2)*Real.exp (A*|t|) := by gcongr; exact polynomial_le_exp 3 t
      _ = _ := by rw [show (A+3)*|t| = 3*|t|+A*|t| by ring,Real.exp_add]; ring
  have hi := integrable_gaussian_mul_of_exp_bound hc (by positivity : 0 ≤ 1/T^2)
    (by linarith : 0 ≤ A+3) (by positivity : 0 < 1/T^2) hb 0
  convert hi using 1
  funext t
  simp only [spectralFactor,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_pow,
    sq_abs,abs_of_nonneg (show 0 ≤ t^2+1/4 by positivity),sub_zero,F]
  rw [show -(t/T)^2 = -(1/T^2)*t^2 by ring]
  ring

/-- Actual domination for any measurable positive-axis smooth kernel with coarse derivative bounds. -/
theorem dominatedJets_spectralIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → ExpJetsOn (Ici a) B) :
    DominatedJets (spectralIntegrand χ T d c N B) := by
  have hmeas (x : Space) : StronglyMeasurable (fun t => spectralIntegrand χ T d c N B t x) := by
    apply Measurable.stronglyMeasurable
    exact (by unfold spectralFactor; fun_prop : Measurable (fun t : ℝ => (spectralFactor T t : ℂ))).mul
      (measurable_spatialWeight χ hd hc hN B hm x)
  have hs (t : ℝ) := contDiff_spectralIntegrand χ T t hd hc hN B (hB t)
  refine ⟨fun k x => (stronglyMeasurable_iteratedFDeriv _ hmeas hs k x).aestronglyMeasurable, ?_⟩
  intro k
  obtain ⟨C,A,hC,hA,hh⟩ := expJetsOn_spatialWeight_univ χ hd hc hN B hB hb k
  refine ⟨fun t => C*(|spectralFactor T t| *Real.exp (A*|t|)),
    (integrable_spectral_envelope hT hA).const_mul C,?_⟩
  intro t x
  have he : spectralIntegrand χ T d c N B t =
      (spectralFactor T t : ℂ) • spatialWeight χ t d c N (B t) := rfl
  rw [he,iteratedFDeriv_const_smul_apply
    ((contDiff_spatialWeight χ t hd hc hN (B t) (hB t)).of_le (by simp)).contDiffAt,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |spectralFactor T t| *(C*Real.exp (A*|t|)) :=
      mul_le_mul_of_nonneg_left (hh k le_rfl t x (mem_univ _)) (abs_nonneg _)
    _ = _ := by ring

/-- The previously explicit plus dominated-jets obligation is now discharged for the actual weight. -/
theorem actual_plus_dominatedJets {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    DominatedJets (spectralIntegrand χ T d c N plusKernel) :=
  dominatedJets_spectralIntegrand χ hT hd hc hN plusKernel contDiffOn_plusKernel
    (fun _ hx => measurable_plusKernel hx) (fun _ ha => expJetsOn_plusKernel ha)

/-- The actual minus coupled weight has the same full measurable and integrable derivative control. -/
theorem actual_minus_dominatedJets {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    DominatedJets (spectralIntegrand χ T d c N minusKernel) :=
  dominatedJets_spectralIntegrand χ hT hd hc hN minusKernel contDiffOn_minusKernel
    (fun _ hx => measurable_minusKernel hx) (fun _ ha => expJetsOn_minusKernel ha)

/-- A genuine actual integrated plus Schwartz weight, without a domination hypothesis. -/
def actualPlusIntegratedSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) : SchwartzMap Space ℂ :=
  integratedSchwartz χ T hd hc hN plusKernel contDiffOn_plusKernel
    (actual_plus_dominatedJets χ hT hd hc hN)

def actualMinusIntegratedSchwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) : SchwartzMap Space ℂ :=
  integratedSchwartz χ T hd hc hN minusKernel contDiffOn_minusKernel
    (actual_minus_dominatedJets χ hT hd hc hN)

/-- The genuine coupled plus parameter integral is integrable and C-infinity in space. -/
theorem actual_plus_integrable_smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∀ x, Integrable (fun t => spectralIntegrand χ T d c N plusKernel t x)) ∧
      ContDiff ℝ ∞ (integratedWeight χ T d c N plusKernel) :=
  ⟨integrable_spectralIntegrand χ T d c N plusKernel (actual_plus_dominatedJets χ hT hd hc hN),
    contDiff_integratedWeight χ T hd hc hN plusKernel contDiffOn_plusKernel
      (actual_plus_dominatedJets χ hT hd hc hN)⟩

theorem actual_minus_integrable_smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0 < T) (hd : 0 < d) (hc : 0 < c)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∀ x, Integrable (fun t => spectralIntegrand χ T d c N minusKernel t x)) ∧
      ContDiff ℝ ∞ (integratedWeight χ T d c N minusKernel) :=
  ⟨integrable_spectralIntegrand χ T d c N minusKernel (actual_minus_dominatedJets χ hT hd hc hN),
    contDiff_integratedWeight χ T hd hc hN minusKernel contDiffOn_minusKernel
      (actual_minus_dominatedJets χ hT hd hc hN)⟩

/-- Spatial continuity and actual parameter measurability give jointly measurable derivative jets. -/
theorem stronglyMeasurable_joint_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Space → E) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    (hd : ∀ t, ContDiff ℝ ∞ (F t)) (k : ℕ) :
    StronglyMeasurable (fun p : ℝ × Space => iteratedFDeriv ℝ k (F p.1) p.2) := by
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun t => (hd t).continuous_iteratedFDeriv (by simp : (k : WithTop ℕ∞) ≤ ∞))
    (fun x => stronglyMeasurable_iteratedFDeriv F hm hd k x)
  exact h.comp_measurable measurable_swap

/-- Joint measurable actual spectral derivative jets for either sign. -/
theorem jointly_measurable_spectral_jets {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x)) (k : ℕ) :
    StronglyMeasurable (fun p : ℝ × Space =>
      iteratedFDeriv ℝ k (spectralIntegrand χ T d c N B p.1) p.2) := by
  apply stronglyMeasurable_joint_iteratedFDeriv
  · intro x
    apply Measurable.stronglyMeasurable
    exact (by unfold spectralFactor; fun_prop : Measurable (fun t : ℝ => (spectralFactor T t : ℂ))).mul
      (measurable_spatialWeight χ hd hc hN B hm x)
  · intro t
    exact contDiff_spectralIntegrand χ T t hd hc hN B (hB t)

theorem actual_jointly_measurable_spectral_jets {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i)
    (k : ℕ) :
    StronglyMeasurable (fun p : ℝ × Space =>
      iteratedFDeriv ℝ k (spectralIntegrand χ T d c N plusKernel p.1) p.2) ∧
    StronglyMeasurable (fun p : ℝ × Space =>
      iteratedFDeriv ℝ k (spectralIntegrand χ T d c N minusKernel p.1) p.2) :=
  ⟨jointly_measurable_spectral_jets χ T hd hc hN plusKernel contDiffOn_plusKernel
      (fun _ hx => measurable_plusKernel hx) k,
    jointly_measurable_spectral_jets χ T hd hc hN minusKernel contDiffOn_minusKernel
      (fun _ hx => measurable_minusKernel hx) k⟩

theorem actual_integrated_poisson_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N plusKernel (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N plusKernel m :=
  CoupledPoissonWeight.actual_integrated_poisson_plus χ T hd hN
    (actual_plus_dominatedJets χ hT hd
      (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN)

theorem actual_integrated_poisson_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d) {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N minusKernel (latticePoint 3 1 n)) =
    ∑' m : Fin 3 → ℤ, (χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N minusKernel m :=
  CoupledPoissonWeight.actual_integrated_poisson_minus χ T hd hN
    (actual_minus_dominatedJets χ hT hd
      (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN)

theorem actual_integrated_absolute_summability_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    Summable (fun n : Fin 3 → ℤ => ‖weightPlus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N plusKernel (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N plusKernel m‖) :=
  CoupledPoissonWeight.actual_integrated_absolute_summability_plus χ T hd hN
    (actual_plus_dominatedJets χ hT hd
      (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN)

theorem actual_integrated_absolute_summability_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d)
    {N : Fin 3 → ℝ} (hN : ∀ i, 0 < N i) :
    Summable (fun n : Fin 3 → ℤ => ‖weightMinus (r := r) χ (frequencyVector n) *
      integratedWeight χ T d ((q*r : ℕ) : ℝ) N minusKernel (latticePoint 3 1 n)‖) ∧
    Summable (fun m : Fin 3 → ℤ => ‖(χ (-1) * CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      integratedTransform χ T d ((q*r : ℕ) : ℝ) N minusKernel m‖) :=
  CoupledPoissonWeight.actual_integrated_absolute_summability_minus χ T hd hN
    (actual_minus_dominatedJets χ hT hd
      (show (0 : ℝ) < (q*r : ℕ) by exact_mod_cast NeZero.pos (q*r)) hN)

end DirichletWeylBound.CoupledPoissonDomination
