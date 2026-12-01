module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalAdmissibleScales
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrimalDTruncation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalDyadicSeries
open Complex PrimalPositiveLattice UncutPrimalTerms NaturalAdmissibleScales

abbrev RefinedIndex := Index × DyadicSeries.Scale

def value (v : Index) (s : DyadicSeries.Scale) : ℝ := DyadicPoisson.value s (point v.2)

lemma value_nonneg (v : Index) (s : DyadicSeries.Scale) : 0≤value v s :=
  DyadicSeries.weight_nonneg _ _

lemma summable_value (v : Index) : Summable (value v) := DyadicSeries.summable_weight _

lemma sum_value (v : Index) : ∑'s,value v s=1 := DyadicSeries.tsum_weight _ (point_one_le v.2)

/-- Refine by the actual original three-variable partition, with no change of summand. -/
def refined (f : Index → ℂ) (w : RefinedIndex) : ℂ := (value w.1 w.2:ℂ)*f w.1

lemma summable_norm_refined {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) :
    Summable (fun w => ‖refined f w‖) := by
  simpa only [refined,Complex.real_smul] using DyadicSeries.summable_partition f hf value
    value_nonneg summable_value sum_value

lemma sum_refined {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) :
    (∑'w,refined f w)=∑'v,f v := by
  rw [(summable_norm_refined hf).of_norm.tsum_prod]
  apply tsum_congr
  intro v
  change (∑'s,(value v s:ℂ)*f v)=f v
  simp only [← Complex.real_smul]
  rw [(summable_value v).tsum_smul_const,sum_value,one_smul]

/-- One fixed summable majorant retaining the complete dyadic multiplicity. -/
def majorant (w : RefinedIndex) : ℝ := value w.1 w.2*PrimalPositiveLattice.weight w.1

lemma majorant_nonneg (w : RefinedIndex) : 0≤majorant w :=
  mul_nonneg (value_nonneg _ _) (weight_pos _).le

lemma summable_majorant : Summable majorant := by
  apply (summable_prod_of_nonneg (fun w => majorant_nonneg w)).mpr
  refine ⟨fun v => (summable_value v).mul_right (PrimalPositiveLattice.weight v),?_⟩
  simpa only [majorant,tsum_mul_right,sum_value,one_mul] using PrimalPositiveLattice.summable_weight

lemma sum_majorant : (∑'w,majorant w)=∑'v,PrimalPositiveLattice.weight v := by
  rw [summable_majorant.tsum_prod]
  simp only [majorant,tsum_mul_right,sum_value,one_mul]

/-- Keep precisely the actual admissible natural dyadic scales, depending on d. -/
def kept (q : ℕ) (T η : ℝ) (f : Index → ℂ) (w : RefinedIndex) : ℂ := by
  classical
  exact if Good q T η w.1.1 w.2 then refined f w else 0

/-- Literal complement of the admissible scales. -/
def rejected (q : ℕ) (T η : ℝ) (f : Index → ℂ) (w : RefinedIndex) : ℂ := by
  classical
  exact if Good q T η w.1.1 w.2 then 0 else refined f w

lemma norm_kept_le (q : ℕ) (T η : ℝ) (f : Index → ℂ) (w : RefinedIndex) :
    ‖kept q T η f w‖≤‖refined f w‖ := by
  unfold kept
  split_ifs <;> simp

lemma norm_rejected_le (q : ℕ) (T η : ℝ) (f : Index → ℂ) (w : RefinedIndex) :
    ‖rejected q T η f w‖≤‖refined f w‖ := by
  unfold rejected
  split_ifs <;> simp

lemma summable_norm_kept {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) (q : ℕ) (T η : ℝ) :
    Summable (fun w => ‖kept q T η f w‖) :=
  (summable_norm_refined hf).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_kept_le q T η f)

lemma summable_norm_rejected {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) (q : ℕ) (T η : ℝ) :
    Summable (fun w => ‖rejected q T η f w‖) :=
  (summable_norm_refined hf).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_rejected_le q T η f)

/-- Exact absolutely convergent original minus good-dyadic identity. -/
theorem difference_eq_rejected {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) (q : ℕ) (T η : ℝ) :
    (∑'v,f v)-(∑'w,kept q T η f w)=∑'w,rejected q T η f w := by
  have he : (∑'v,f v)=(∑'w,kept q T η f w)+(∑'w,rejected q T η f w) := by
    rw [← sum_refined hf,← (summable_norm_kept hf q T η).of_norm.tsum_add
      (summable_norm_rejected hf q T η).of_norm]
    apply tsum_congr
    intro w
    simp only [kept,rejected]
    split_ifs <;> simp
  rw [he]
  ring

/-- The literal refined plus term is the checked original sampled dyadic spatial block. -/
lemma refined_plus_sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (w : RefinedIndex) : refined (term (r:=r) χ T false) w=
      if w.1.1.val.Coprime q then (PrimalOuterDecay.coefficient w.1.1.val:ℂ)*
        PrimalNaturalBlock.plusTerm (r:=r) χ T w.1.1 w.2 (integerPoint w.1.2) else 0 :=
  plus_sample (r:=r) χ T w.2 w.1

lemma refined_minus_sample {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (w : RefinedIndex) : refined (term (r:=r) χ T true) w=
      if w.1.1.val.Coprime q then (PrimalOuterDecay.coefficient w.1.1.val:ℂ)*
        PrimalNaturalBlock.minusTerm (r:=r) χ T w.1.1 w.2 (integerPoint w.1.2) else 0 :=
  minus_sample (r:=r) χ T w.2 w.1

end DirichletWeylBound.NaturalDyadicSeries
