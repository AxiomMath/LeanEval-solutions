module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicL2Functions
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveComplexL2Tests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogarithmicL2Unitary
open MeasureTheory Set LogarithmicL2Functions

abbrev H := PositiveComplexL2Tests.H
abbrev K := Lp ℂ 2 (volume : Measure ℝ)

/-- Forward logarithmic L² class with the actual half-density. -/
def forward (f : H) : K := (memLp_lift (Lp.memLp f)).toLp (lift f)

/-- Inverse logarithmic L² class with the actual inverse half-density. -/
def backward (g : K) : H := (memLp_lower (Lp.memLp g)).toLp (lower g)

lemma forward_ae (f : H) : (forward f : ℝ → ℂ) =ᵐ[volume] lift f :=
  MemLp.coeFn_toLp _

lemma backward_ae (g : K) :
    (backward g : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] lower g :=
  MemLp.coeFn_toLp _

lemma backward_forward (f : H) : backward (forward f) = f := by
  apply Lp.ext
  refine (backward_ae _).trans ((ae_lower (forward_ae f)).trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact lower_lift f hy

lemma forward_backward (g : K) : forward (backward g) = g := by
  apply Lp.ext
  refine (forward_ae _).trans ((ae_lift (backward_ae g)).trans ?_)
  exact Filter.Eventually.of_forall (lift_lower g)

lemma forward_add (f g : H) : forward (f+g) = forward f + forward g := by
  apply Lp.ext
  filter_upwards [forward_ae (f+g), forward_ae f, forward_ae g,
    LogarithmicMeasure.quasi_exp.ae (Lp.coeFn_add f g),
    Lp.coeFn_add (forward f) (forward g)] with r hfg hf hg he hadd
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  simp only [lift, he, Pi.add_apply, mul_add]

lemma forward_smul (c : ℂ) (f : H) : forward (c • f) = c • forward f := by
  apply Lp.ext
  filter_upwards [forward_ae (c • f), forward_ae f,
    LogarithmicMeasure.quasi_exp.ae (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (forward f)] with r hcf hf he hsmul
  rw [hcf, hsmul, Pi.smul_apply, hf]
  simp only [lift, he, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

lemma inner_forward (f g : H) : inner ℂ (forward f) (forward g) = inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def, ← integral_inner_lift]
  apply integral_congr_ae
  filter_upwards [forward_ae f, forward_ae g] with r hf hg
  rw [hf, hg]

lemma norm_forward (f : H) : ‖forward f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans
    ((congrArg Complex.re (inner_forward f f)).trans
      (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

/-- The genuine complex-linear unitary between positive dy and ordinary logarithmic dr. -/
def equiv : H ≃ₗᵢ[ℂ] K where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  map_add' := forward_add
  map_smul' := forward_smul
  norm_map' := norm_forward

lemma equiv_ae (f : H) : (equiv f : ℝ → ℂ) =ᵐ[volume] lift f := forward_ae f

lemma equiv_symm_ae (g : K) :
    (equiv.symm g : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] lower g := backward_ae g

/-- Exact forward representative for any original L² function. -/
lemma equiv_toLp {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    equiv (hf.toLp f) = (memLp_lift hf).toLp (lift f) := by
  apply Lp.ext
  exact ((equiv_ae _).trans (ae_lift hf.coeFn_toLp)).trans
    (MemLp.coeFn_toLp _).symm

/-- Exact inverse representative for any original logarithmic L² function. -/
lemma equiv_symm_toLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    equiv.symm (hg.toLp g) = (memLp_lower hg).toLp (lower g) := by
  apply Lp.ext
  exact ((equiv_symm_ae _).trans (ae_lower hg.coeFn_toLp)).trans
    (MemLp.coeFn_toLp _).symm

/-- The compact test class used by the original Eisenstein channel retains its literal lift. -/
lemma equiv_test (f : PositiveComplexL2Tests.space) :
    equiv (PositiveComplexL2Tests.toLp f) =
      (memLp_lift (PositiveComplexL2Tests.memLp f)).toLp (lift f.val) :=
  equiv_toLp (PositiveComplexL2Tests.memLp f)

end DirichletWeylBound.LogarithmicL2Unitary
