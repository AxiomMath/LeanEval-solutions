module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ExponentialPhaseCoefficients

def domain (p s : ℝ) : Set ℝ := {u | p*Real.exp u-s ≠ 0}
def invDeriv (p s u : ℝ) : ℂ := ((p*Real.exp u-s : ℝ) : ℂ)⁻¹
def ratio (p s u : ℝ) : ℂ := ((p*Real.exp u : ℝ) : ℂ)/((p*Real.exp u-s : ℝ) : ℂ)

lemma isOpen_domain (p s : ℝ) : IsOpen (domain p s) := by
  exact isOpen_ne.preimage (by fun_prop : Continuous (fun u : ℝ => p*Real.exp u-s))

lemma denominator_ne_zero {p s u : ℝ} (hu : u ∈ domain p s) :
    ((p*Real.exp u-s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu

lemma contDiffOn_invDeriv (p s : ℝ) : ContDiffOn ℝ ∞ (invDeriv p s) (domain p s) := by
  unfold invDeriv
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => p*Real.exp u-s))).contDiffOn.inv
    (fun u hu => denominator_ne_zero hu)

lemma contDiffOn_ratio (p s : ℝ) : ContDiffOn ℝ ∞ (ratio p s) (domain p s) := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => p*Real.exp u))).contDiffOn.mul
    (contDiffOn_invDeriv p s)

lemma hasDerivAt_invDeriv {p s u : ℝ} (hu : u ∈ domain p s) :
    HasDerivAt (invDeriv p s) (-invDeriv p s u*ratio p s u) u := by
  have hn := denominator_ne_zero hu
  refine HasDerivAt.congr_deriv
    ((((Real.hasDerivAt_exp u).const_mul p).sub_const s).ofReal_comp.inv hn) ?_
  simp only [invDeriv, ratio]
  field_simp

lemma hasDerivAt_ratio {p s u : ℝ} (hu : u ∈ domain p s) :
    HasDerivAt (ratio p s) (ratio p s u-ratio p s u*ratio p s u) u := by
  have hn := denominator_ne_zero hu
  refine HasDerivAt.congr_deriv
    (((Real.hasDerivAt_exp u).const_mul p).ofReal_comp.div
    (((Real.hasDerivAt_exp u).const_mul p).sub_const s).ofReal_comp hn) ?_
  simp only [ratio]
  field_simp

lemma norm_iteratedDeriv_mul_le {S : Set ℝ} (hS : IsOpen S) {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) {u : ℝ} (hu : u ∈ S) (n : ℕ) :
    ‖iteratedDeriv n (fun u => f u*g u) u‖ ≤ ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ)*‖iteratedDeriv i f u‖*‖iteratedDeriv (n-i) g u‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hS.uniqueDiffOn hu (n := n) (by simp)
  have he (i : ℕ) (f : ℝ → ℂ) : iteratedFDerivWithin ℝ i f S u = iteratedFDeriv ℝ i f u :=
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i hS hu
  simp only [he,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h

lemma iteratedDeriv_invDeriv_succ (n : ℕ) {p s u : ℝ} (hu : u ∈ domain p s) :
    iteratedDeriv (n+1) (invDeriv p s) u =
      -iteratedDeriv n (fun v => invDeriv p s v*ratio p s v) u := by
  rw [iteratedDeriv_succ']
  have he : Set.EqOn (deriv (invDeriv p s)) (fun v => -(invDeriv p s v*ratio p s v)) (domain p s) := by
    intro v hv
    rw [(hasDerivAt_invDeriv hv).deriv]
    ring
  rw [he.iteratedDeriv_of_isOpen (isOpen_domain p s) n hu,iteratedDeriv_fun_neg]

lemma iteratedDeriv_ratio_succ (n : ℕ) {p s u : ℝ} (hu : u ∈ domain p s) :
    iteratedDeriv (n+1) (ratio p s) u = iteratedDeriv n (ratio p s) u-
      iteratedDeriv n (fun v => ratio p s v*ratio p s v) u := by
  rw [iteratedDeriv_succ']
  have he : Set.EqOn (deriv (ratio p s)) (fun v => ratio p s v-ratio p s v*ratio p s v) (domain p s) :=
    fun v hv => (hasDerivAt_ratio hv).deriv
  rw [he.iteratedDeriv_of_isOpen (isOpen_domain p s) n hu]
  have hc := (contDiffOn_ratio p s).contDiffAt ((isOpen_domain p s).mem_nhds hu)
  exact iteratedDeriv_fun_sub (hc.of_le (by simp)) ((hc.mul hc).of_le (by simp))

lemma base_bound {b c p s u : ℝ} (hc : 0 < c) (hp : p ∈ Icc (0 : ℝ) 1)
    (hu : u ≤ b) (hd : c ≤ |p*Real.exp u-s|) :
    ‖invDeriv p s u‖ ≤ 1/c ∧ ‖ratio p s u‖ ≤ Real.exp b/c := by
  have hd0 := hc.trans_le hd
  have hp1 := hp.2
  constructor
  · simp only [invDeriv,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact (inv_anti₀ hc hd).trans_eq (by ring)
  · simp only [ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp.1,abs_of_pos (Real.exp_pos u)]
    calc
      _ ≤ (1*Real.exp b)/c := by gcongr
      _ = _ := by ring

lemma exists_inverse_deriv_bound (n : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ p s : ℝ, p ∈ Icc (0 : ℝ) 1 → ∀ i ≤ n, ∀ u : ℝ,
      u ≤ b → c ≤ |p*Real.exp u-s| →
      ‖iteratedDeriv i (invDeriv p s) u‖ ≤ C ∧ ‖iteratedDeriv i (ratio p s) u‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨1+1/c+Real.exp b/c,by positivity,?_⟩
    intro p s hp i hi u hu hd
    have : i = 0 := by omega
    subst i
    simp only [iteratedDeriv_zero]
    have h := base_bound hc hp hu hd
    constructor <;> linarith [h.1,h.2,div_pos (Real.exp_pos b) hc,one_div_pos.mpr hc]
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih
    let D : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*C*C
    have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => by positivity)
    refine ⟨C+D+1,by positivity,?_⟩
    intro p s hp i hi u hu hd
    by_cases hin : i ≤ n
    · exact ⟨(hb p s hp i hin u hu hd).1.trans (by linarith), (hb p s hp i hin u hu hd).2.trans (by linarith)⟩
    have hie : i = n+1 := by omega
    subst i
    have huD : u ∈ domain p s := by
      change p*Real.exp u-s ≠ 0
      exact abs_pos.mp (hc.trans_le hd)
    rw [iteratedDeriv_invDeriv_succ n huD,iteratedDeriv_ratio_succ n huD,norm_neg]
    have hprod (f g : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (domain p s)) (hg : ContDiffOn ℝ ∞ g (domain p s))
        (hfb : ∀ i ≤ n, ‖iteratedDeriv i f u‖ ≤ C) (hgb : ∀ i ≤ n, ‖iteratedDeriv i g u‖ ≤ C) :
        ‖iteratedDeriv n (fun v => f v*g v) u‖ ≤ D := by
      apply (norm_iteratedDeriv_mul_le (isOpen_domain p s) hf hg huD n).trans
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hi') (by positivity))
        (hgb (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    have h₁ := hprod _ _ (contDiffOn_invDeriv p s) (contDiffOn_ratio p s)
      (fun i hi => (hb p s hp i hi u hu hd).1) (fun i hi => (hb p s hp i hi u hu hd).2)
    have h₂ := hprod _ _ (contDiffOn_ratio p s) (contDiffOn_ratio p s)
      (fun i hi => (hb p s hp i hi u hu hd).2) (fun i hi => (hb p s hp i hi u hu hd).2)
    constructor
    · linarith
    · exact (norm_sub_le _ _).trans ((add_le_add (hb p s hp n le_rfl u hu hd).2 h₂).trans (by linarith))

end DirichletWeylBound.ExponentialPhaseCoefficients
