module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveRowGCD
public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveRowSeries
open Complex PrimitiveRowGCD

/-- A genuine weighted integral-row Dirichlet summand. -/
def term (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) (c : ℕ+) (d : ℕ) : ℂ :=
  K (c:ZMod q) (d:ZMod q)*(c:ℂ)^(-w)

lemma summable_all_weight (q : ℕ+) {σ : ℝ} (hσ : 2 < σ) :
    Summable (fun x : PrimitiveRowGCD.All q=>(x.1:ℝ)^(-σ)) := by
  apply (summable_sigma_of_nonneg (fun x=>Real.rpow_nonneg (by positivity) _)).mpr
  constructor
  · intro c
    exact Summable.of_finite
  · have h : Summable (fun c : ℕ+=>(q:ℝ)*(c:ℝ)^(1-σ)) :=
      (summable_pnat_iff_summable_nat.mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left (q:ℝ)
    convert h using 1
    ext c
    rw [tsum_fintype]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    have hc : 0 < (c:ℝ) := by exact_mod_cast c.property
    rw [Real.rpow_sub hc,Real.rpow_one,div_eq_mul_inv,←Real.rpow_neg hc.le]
    ring

lemma norm_term_le (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) (c : ℕ+) (d : ℕ) :
    ‖term q K w c d‖ ≤ ‖K‖*(c:ℝ)^(-w.re) := by
  have hpow : ‖(c:ℂ)^(-w)‖=(c:ℝ)^(-w.re) := by
    change ‖(((c:ℕ):ℝ):ℂ)^(-w)‖=_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast c.property)]
    simp
  rw [term,norm_mul,hpow]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (K (c:ZMod q)) (d:ZMod q)).trans
    (norm_le_pi_norm K (c:ZMod q))) (by positivity)

lemma summable_all_norm (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 2 < w.re) :
    Summable (fun x : PrimitiveRowGCD.All q=>‖term q K w x.1 x.2.val‖) :=
  ((summable_all_weight q hw).mul_left ‖K‖).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun _=>norm_term_le q K w _ _)

/-- Forget only the primitive predicate, preserving the actual integer row. -/
def forget (q : ℕ+) (x : Primitive q) : PrimitiveRowGCD.All q := ⟨x.1,x.2.val⟩

lemma forget_injective (q : ℕ+) : Function.Injective (forget q) := by
  rintro ⟨c,d⟩ ⟨e,f⟩ h
  have hc : c=e := congrArg Sigma.fst h
  subst e
  have hd : d.val=f.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have he : d=f := Subtype.ext hd
  subst f
  rfl

lemma summable_primitive_norm (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 2 < w.re) :
    Summable (fun x : Primitive q=>‖term q K w x.1 x.2.val.val‖) :=
  by
  have h := (summable_all_norm q K hw).comp_injective (forget_injective q)
  change Summable (fun x : Primitive q=>‖term q K w x.1 x.2.val.val‖) at h
  exact h

/-- Absolutely convergent unrestricted integral-row series when Re(w)>2. -/
def full (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) : ℂ :=
  ∑' x : PrimitiveRowGCD.All q,term q K w x.1 x.2.val

/-- Absolutely convergent primitive integral-row series when Re(w)>2. -/
def primitive (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (w : ℂ) : ℂ :=
  ∑' x : Primitive q,term q K w x.1 x.2.val.val

lemma full_eq_fiberwise (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 2 < w.re) :
    full q K w=∑' c : ℕ+,∑ d : Fin ((c:ℕ)*(q:ℕ)),term q K w c d.val := by
  rw [full,(summable_all_norm q K hw).of_norm.tsum_sigma]
  apply tsum_congr
  intro c
  exact tsum_fintype _

lemma primitive_eq_fiberwise (q : ℕ+) (K : ZMod q → ZMod q → ℂ) {w : ℂ} (hw : 2 < w.re) :
    primitive q K w=∑' c : ℕ+,∑ d : PrimitiveResidueRows.Row c q,term q K w c d.val.val := by
  rw [primitive,(summable_primitive_norm q K hw).of_norm.tsum_sigma]
  apply tsum_congr
  intro c
  exact tsum_fintype _

end DirichletWeylBound.PrimitiveRowSeries
