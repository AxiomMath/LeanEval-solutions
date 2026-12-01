module
import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.Positivity.Finset
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.PrimalPositiveLattice

abbrev Index := ℕ+ × (Fin 3 → ℕ+)

@[expose] def coordinate (n : ℕ+) : ℝ := 1/(n:ℝ)^2

@[expose] def weight (v : Index) : ℝ := coordinate v.1 * ∏i,coordinate (v.2 i)

lemma coordinate_pos (n : ℕ+) : 0<coordinate n := by unfold coordinate;positivity

lemma coordinate_le_one (n : ℕ+) : coordinate n≤1 := by
  have hn : (1:ℝ)≤n := by exact_mod_cast n.property
  unfold coordinate
  apply (div_le_one (by positivity)).mpr
  nlinarith

lemma weight_pos (v : Index) : 0<weight v := by
  unfold weight
  exact mul_pos (coordinate_pos _) (Finset.prod_pos (fun i _ => coordinate_pos _))

lemma primal_product_le_one (n : Fin 3 → ℕ+) : (∏i,coordinate (n i))≤1 :=
  Finset.prod_le_one₀ (fun i _ => (coordinate_pos (n i)).le) (fun i _ => coordinate_le_one (n i))

lemma weight_le_d (v : Index) : weight v≤coordinate v.1 :=
  mul_le_of_le_one_right (coordinate_pos _).le (primal_product_le_one _)

lemma weight_le_n (v : Index) (i : Fin 3) : weight v≤coordinate (v.2 i) := by
  have h := Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
    (fun j (_ : j∈(Finset.univ : Finset (Fin 3))) => (coordinate_pos (v.2 j)).le)
    (fun j _ _ => coordinate_le_one (v.2 j))
  exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun j _ => (coordinate_pos (v.2 j)).le) : 0≤∏j,coordinate (v.2 j))
    (coordinate_le_one v.1)).trans (by simpa only [Finset.prod_singleton] using h)

lemma weight_le_one (v : Index) : weight v≤1 := (weight_le_d v).trans (coordinate_le_one _)

lemma summable_coordinate : Summable coordinate := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact h.comp_injective Subtype.val_injective

lemma summable_weight : Summable weight := by
  have h := summable_coordinate
  have h0 := fun n => (coordinate_pos n).le
  have h2 := h.mul_of_nonneg h h0 h0
  have h3 := h.mul_of_nonneg h2 h0 (fun n => mul_nonneg (h0 n.1) (h0 n.2))
  have h4 := h.mul_of_nonneg h3 h0 (fun n => mul_nonneg (h0 n.1) (mul_nonneg (h0 n.2.1) (h0 n.2.2)))
  have hi : Function.Injective (fun v : Index => (v.1,v.2 0,v.2 1,v.2 2)) := by
    intro v w he
    apply Prod.ext
    · exact congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.1) he
    apply funext
    intro i
    have h0 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.1) he
    have h1 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.2.1) he
    have h2 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.2.2) he
    fin_cases i <;> assumption
  change Summable (fun v : Index => weight v)
  simpa only [Function.comp_def,weight,Fin.prod_univ_three,mul_assoc] using h4.comp_injective hi

/-- One finite box in all four independent positive variables. -/
@[expose] def box (R : ℕ+) : Finset Index := (Finset.Iic R).product (Fintype.piFinset (fun _ => Finset.Iic R))

lemma mem_box {R : ℕ+} {v : Index} : v∈box R ↔ v.1≤R ∧ ∀i,v.2 i≤R := by
  simp only [box,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Iic,Fintype.mem_piFinset]

lemma not_mem_box {R : ℕ+} {v : Index} : v∉box R ↔ R<v.1 ∨ ∃i,R<v.2 i := by
  simp only [mem_box,not_and_or,not_forall,not_le]

lemma squared_weight_tail {R : ℕ+} {v : Index} (hv : v∉box R) :
    weight v^2≤(R:ℝ)⁻¹^2*weight v := by
  have hcoord {n : ℕ+} (hn : R<n) : coordinate n≤(R:ℝ)⁻¹^2 := by
    have hn' : (R:ℝ)<n := by exact_mod_cast hn
    unfold coordinate
    rw [inv_pow,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [show (0:ℝ)<R by positivity]
  have hw : weight v≤(R:ℝ)⁻¹^2 := by
    rcases not_mem_box.mp hv with hd|⟨i,hi⟩
    · exact (weight_le_d v).trans (hcoord hd)
    · exact (weight_le_n v i).trans (hcoord hi)
  simpa only [sq] using mul_le_mul_of_nonneg_right hw (weight_pos v).le

/-- The literal union tail d>R or some n_i>R. -/
@[expose] def tail (R : ℕ+) (f : Index → ℂ) (v : Index) : ℂ := if v∈box R then 0 else f v

lemma summable_norm {f : Index → ℂ} {A : ℝ} (hA : 0≤A)
    (hf : ∀v,‖f v‖≤A*weight v^2) : Summable (fun v => ‖f v‖) := by
  apply (summable_weight.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v
  exact (hf v).trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [weight_le_one v,(weight_pos v).le] : weight v^2≤weight v) hA)

lemma summable_norm_tail {f : Index → ℂ} (hf : Summable (fun v => ‖f v‖)) (R : ℕ+) :
    Summable (fun v => ‖tail R f v‖) := by
  refine (hf.indicator (↑(box R) : Set Index)ᶜ).congr (fun v => ?_)
  simp only [tail,Set.indicator,Set.mem_compl_iff,Finset.mem_coe]
  split_ifs <;> simp_all

lemma decomposition {f : Index → ℂ} (hf : Summable f) (R : ℕ+) :
    (∑'v,f v)=(∑v∈box R,f v)+(∑'v,tail R f v) := by
  rw [← hf.sum_add_tsum_compl (s:=box R),tsum_subtype]
  simp only [tail,Set.indicator,Set.mem_compl_iff,Finset.mem_coe,ite_not]

lemma sum_norm_tail_le {f : Index → ℂ} {A : ℝ} (hA : 0≤A) (R : ℕ+)
    (hf : ∀v,‖f v‖≤A*weight v^2) :
    (∑'v,‖tail R f v‖)≤A*(R:ℝ)⁻¹^2*(∑'v,weight v) := by
  have hs := summable_norm_tail (summable_norm hA hf) R
  have hm := summable_weight.mul_left (A*(R:ℝ)⁻¹^2)
  calc
    _ ≤ ∑'v,A*(R:ℝ)⁻¹^2*weight v := hs.tsum_le_tsum (fun v => ?_) hm
    _ = _ := summable_weight.tsum_mul_left _
  unfold tail
  split_ifs with hv
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (weight_pos v).le
  · exact (hf v).trans ((mul_le_mul_of_nonneg_left (squared_weight_tail hv) hA).trans_eq (by ring))

end DirichletWeylBound.PrimalPositiveLattice
