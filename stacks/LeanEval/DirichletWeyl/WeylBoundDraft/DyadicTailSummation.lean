module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailDecay
public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicTailSummation

abbrev Scale := (ℕ×ℕ)×ℕ
abbrev Index := ℕ×Scale

def geometric (n : Scale) : ℝ := (1/2:ℝ)^n.1.1*(1/2:ℝ)^n.1.2*(1/2:ℝ)^n.2
def volume (n : Scale) : ℝ := (2:ℝ)^n.1.1*2^n.1.2*2^n.2
def weight (v : Index) : ℝ := (((v.1+1:ℕ):ℝ)^11)⁻¹*geometric v.2

lemma geometric_nonneg (n : Scale) : 0≤geometric n := by unfold geometric;positivity
lemma nonneg (v : Index) : 0≤weight v := by unfold weight;exact mul_nonneg (by positivity) (geometric_nonneg _)
lemma geometric_eq (n : Scale) : geometric n=(volume n)⁻¹ := by
  simp only [geometric,volume,one_div,inv_pow,mul_inv_rev]
  ring

lemma summable_geometric : Summable geometric := by
  have hs : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := hs.mul_of_nonneg hs (fun n => by positivity) (fun n => by positivity)
  exact h2.mul_of_nonneg hs (fun n => by positivity) (fun n => by positivity)

/-- Every positive d and every dyadic zero index is included in the true convergent majorant. -/
lemma summable_weight : Summable weight := by
  have hs : Summable (fun d : ℕ => ((d:ℝ)^11)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hd := (summable_nat_add_iff 1).mpr hs
  exact hd.mul_of_nonneg summable_geometric (fun d => by positivity) geometric_nonneg

theorem sum_bound : ∃C : ℝ,0<C ∧ ∀(A : ℝ),0≤A → ∀f : Index→ℝ,
    (∀v,0≤f v) → (∀v,f v≤A*weight v) → Summable f ∧ (∑'v,f v)≤C*A := by
  refine ⟨|∑'v,weight v|+1,by positivity,?_⟩
  intro A hA f hf hb
  have hs := summable_weight.mul_left A
  have hsf := hs.of_nonneg_of_le hf hb
  refine ⟨hsf,?_⟩
  calc
    _ ≤ ∑'v,A*weight v := hsf.tsum_le_tsum hb hs
    _ = A*(∑'v,weight v) := summable_weight.tsum_mul_left A
    _ ≤ A*(|∑'v,weight v|+1) := by gcongr;linarith [le_abs_self (∑'v,weight v)]
    _ = _ := by ring

end DirichletWeylBound.DyadicTailSummation
