module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveComplexL2Tests
open Set MeasureTheory

/-- Literal compact continuous complex tests supported strictly in the positive half-line. -/
@[expose] def space : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0:ℝ)}
  zero_mem' := ⟨continuous_const,HasCompactSupport.zero,by simp⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,
    (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c,hf.2.1.smul_left,
    (tsupport_smul_subset_right (f := fun _ : ℝ => c) (g := f)).trans hf.2.2⟩

abbrev H := Lp ℂ 2 (volume.restrict (Ioi (0:ℝ)))

lemma continuous (f : space) : Continuous f.val := f.property.1
lemma compact (f : space) : HasCompactSupport f.val := f.property.2.1
lemma positive (f : space) : tsupport f.val ⊆ Ioi (0:ℝ) := f.property.2.2

/-- Genuine tests admit finite positive support bounds required by the original Poincare series. -/
theorem exists_bounds (f : space) : ∃ a b : ℝ, 0 < a ∧ Function.support f.val ⊆ Icc a b := by
  rcases (tsupport f.val).eq_empty_or_nonempty with he | hn
  · refine ⟨1,1,zero_lt_one,fun x hx => ?_⟩
    have hh := subset_tsupport f.val hx
    rw [he] at hh
    exact hh.elim
  obtain ⟨a,ha,hal⟩ := (compact f).isCompact.exists_isLeast hn
  obtain ⟨b,hb,hbu⟩ := (compact f).isCompact.exists_isGreatest hn
  exact ⟨a,b,positive f ha,fun x hx => ⟨hal (subset_tsupport f.val hx),hbu (subset_tsupport f.val hx)⟩⟩

@[expose] def lower (f : space) : ℝ := (exists_bounds f).choose
@[expose] def upper (f : space) : ℝ := (exists_bounds f).choose_spec.choose
lemma lower_pos (f : space) : 0 < lower f := (exists_bounds f).choose_spec.choose_spec.1
lemma support_bounds (f : space) : Function.support f.val ⊆ Icc (lower f) (upper f) :=
  (exists_bounds f).choose_spec.choose_spec.2
lemma zero_below (f : space) {y : ℝ} (hy : y < lower f) : f.val y = 0 := by
  by_contra hn
  exact (not_le_of_gt hy) (support_bounds f hn).1

lemma memLp (f : space) : MemLp f.val 2 (volume.restrict (Ioi (0:ℝ))) :=
  (continuous f).memLp_of_hasCompactSupport (compact f)

/-- The test's actual equivalence class for Lebesgue measure dy on the positive axis. -/
@[expose] def toLp : space →ₗ[ℂ] H where
  toFun f := (memLp f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toLp_ae (f : space) : (toLp f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0:ℝ))] f.val :=
  (memLp f).coeFn_toLp

/-- The exact y*f seed normalization stays in the genuine compact positive test space. -/
@[expose] def heightMul : space →ₗ[ℂ] space where
  toFun f := ⟨fun y => (y:ℂ)*f.val y,
    (Complex.continuous_ofReal.mul (continuous f)),(compact f).mul_left,
    tsupport_mul_subset_right.trans (positive f)⟩
  map_add' f g := by ext y; exact mul_add _ _ _
  map_smul' c f := by ext y; exact mul_left_comm _ _ _

@[simp] lemma heightMul_apply (f : space) (y : ℝ) : (heightMul f).val y = (y:ℂ)*f.val y := rfl

/-- Any continuous test with the original finite positive support bounds is a genuine test. -/
@[expose] def ofBounds (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) : space :=
  ⟨φ,hφ,HasCompactSupport.intro isCompact_Icc (fun y hy => by
    by_contra hn
    exact hy (hs hn)),fun y hy => ha.trans_le
      ((closure_minimal hs isClosed_Icc) hy).1⟩

/-- Real compact tests embed literally as complex functions. -/
@[expose] def ofReal (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi (0:ℝ)) : space :=
  ⟨fun y => (φ y:ℂ), Complex.continuous_ofReal.comp hφ, by
    have he : tsupport (fun y => (φ y:ℂ)) = tsupport φ := by
      change closure {y | (φ y:ℂ) ≠ 0} = closure {y | φ y ≠ 0}
      simp only [Complex.ofReal_ne_zero]
    constructor
    · change IsCompact (tsupport (fun y => (φ y:ℂ)))
      rw [he]
      exact hc
    · rw [he]
      exact hs⟩

end DirichletWeylBound.PositiveComplexL2Tests
