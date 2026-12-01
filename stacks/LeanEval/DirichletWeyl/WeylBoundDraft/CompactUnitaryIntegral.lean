module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CompactUnitaryIntegral
open ProductMellin
variable {d : ℕ}

/-- A compact family integrated against unit-modulus phases has a genuine uniform bound.
The constant comes from the actual amplitude on its compact product support. -/
theorem exists_bound {F : Space d × ℝ → ℂ} (hF : Continuous F)
    {K : Set (Space d)} {L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hz : ∀z v, (z,v)∉K×ˢ L → F (z,v)=0) :
    ∃B : ℝ,0 ≤ B ∧ ∀(φ : ℝ → ℂ),(∀v,‖φ v‖ ≤ 1) → ∀z,
      ‖∫v : ℝ,φ v*F (z,v)‖ ≤ K.indicator (fun _ => B) z := by
  obtain ⟨C,hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0*volume.real L,by positivity,?_⟩
  intro φ hφ z
  by_cases hzK : z∈K
  · rw [Set.indicator_of_mem hzK]
    have he : (∫v : ℝ,φ v*F (z,v))=∫v in L,φ v*F (z,v) := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun v hv => by rw [hz z v (fun h => hv h.2),mul_zero])
    rw [he]
    apply norm_setIntegral_le_of_norm_le_const hL.measure_lt_top
    intro v hv
    rw [norm_mul]
    exact (mul_le_mul (hφ v) ((hC (z,v) ⟨hzK,hv⟩).trans (le_max_left _ _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [Set.indicator_of_notMem hzK]
    have he : (fun v : ℝ => φ v*F (z,v))=0 := by
      funext v
      rw [hz z v (fun h => hzK h.1),mul_zero]
      rfl
    rw [he]
    change ‖∫_v : ℝ,(0:ℂ)‖ ≤ 0
    simp only [integral_zero,norm_zero,le_refl]

/-- An actual compact transverse bound and an integrable scalar kernel justify full Fubini. -/
theorem integrable_kernel_product {G : Space d × ℝ → ℂ} (hG : Measurable G)
    {K : Set (Space d)} (hK : IsCompact K) {B : ℝ} (_hB : 0 ≤ B)
    (hb : ∀z y,‖G (z,y)‖ ≤ K.indicator (fun _ => B) z)
    {k : ℝ → ℂ} (hk : Integrable k) :
    Integrable (fun p : Space d × ℝ => k p.2*G p) := by
  have hi : Integrable (K.indicator (fun _ : Space d => B)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hprod := hi.mul_prod hk.norm
  apply hprod.mono' (hk.aestronglyMeasurable.comp_snd.mul hG.aestronglyMeasurable)
  filter_upwards [] with p
  simp only [Pi.mul_apply,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb p.1 p.2) (norm_nonneg _)).trans_eq (mul_comm _ _)

end DirichletWeylBound.CompactUnitaryIntegral
