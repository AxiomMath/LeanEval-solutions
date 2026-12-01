module

public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundedL2Multiplier
open Complex MeasureTheory
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
variable (w : α → ℂ) (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : 0≤C)
variable (hb : ∀x,‖w x‖≤C)

include hw hb in
lemma memLp (F : Lp ℂ 2 μ) : MemLp (fun x => w x*F x) 2 μ := by
  apply (Lp.memLp F).of_le_mul (c:=C) (hw.mul (Lp.aestronglyMeasurable F))
  filter_upwards [] with x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

@[expose] def value (F : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp μ w hw hb F).toLp (fun x => w x*F x)

lemma value_ae (F : Lp ℂ 2 μ) : (value μ w hw hb F : α→ℂ)=ᵐ[μ] fun x => w x*F x :=
  (memLp μ w hw hb F).coeFn_toLp

@[expose] def linear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := value μ w hw hb
  map_add' F G := by
    apply Lp.ext
    filter_upwards [value_ae μ w hw hb (F+G),value_ae μ w hw hb F,value_ae μ w hw hb G,
      Lp.coeFn_add F G,Lp.coeFn_add (value μ w hw hb F) (value μ w hw hb G)] with x ha hf hg hs ht
    rw [ha,ht,Pi.add_apply,hf,hg,hs,Pi.add_apply,mul_add]
  map_smul' c F := by
    change value μ w hw hb (c • F)=c • value μ w hw hb F
    apply Lp.ext
    filter_upwards [value_ae μ w hw hb (c • F),value_ae μ w hw hb F,
      Lp.coeFn_smul c F,Lp.coeFn_smul c (value μ w hw hb F)] with x hc hf hs ht
    rw [hc,ht,Pi.smul_apply,hf,hs,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

include hC in
lemma norm_value (F : Lp ℂ 2 μ) : ‖value μ w hw hb F‖≤C*‖F‖ := by
  calc
    ‖value μ w hw hb F‖ ≤ ‖(C:ℂ) • F‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [value_ae μ w hw hb F,Lp.coeFn_smul (C:ℂ) F] with x hx hc
      rw [hx,hc,Pi.smul_apply,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = C*‖F‖ := by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]

/-- Actual bounded multiplication on the original L² equivalence classes. -/
@[expose] def operator : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (linear μ w hw hb).mkContinuous C (norm_value μ w hw hC hb)

lemma operator_ae (F : Lp ℂ 2 μ) : (operator μ w hw hC hb F : α→ℂ)=ᵐ[μ] fun x => w x*F x :=
  value_ae μ w hw hb F

lemma norm_operator : ‖operator μ w hw hC hb‖≤C :=
  LinearMap.mkContinuous_norm_le _ hC _

end DirichletWeylBound.BoundedL2Multiplier
