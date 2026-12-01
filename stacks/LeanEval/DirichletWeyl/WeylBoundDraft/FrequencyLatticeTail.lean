module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryLattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
namespace DirichletWeylBound.FrequencyLatticeTail
open OffstationaryLattice

/-- The complete integer cube at an arbitrary real cutoff, including its zero planes. -/
def box (R : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-⌊R⌋) ⌊R⌋)

lemma mem_box {R : ℝ} {m : Fin 3 → ℤ} : m∈box R ↔ ∀i,|(m i:ℝ)|≤R := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
  apply forall_congr'
  intro i
  rw [neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,neg_le,← abs_le]

lemma not_mem_box {R : ℝ} {m : Fin 3 → ℤ} : m∉box R ↔ ∃i,R < |(m i:ℝ)| := by
  simp only [mem_box,not_forall,not_le]

lemma coordinate_le_one (k : ℤ) : 1/(1+|(k:ℝ)|)^2≤1 := by
  apply (div_le_one (by positivity)).mpr
  nlinarith only [abs_nonneg (k:ℝ),sq_nonneg |(k:ℝ)|]

lemma weight_le_coordinate (m : Fin 3 → ℤ) (i : Fin 3) : weight m≤1/(1+|(m i:ℝ)|)^2 := by
  have hh := Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
    (fun j (_ : j∈(Finset.univ : Finset (Fin 3))) =>
      show 0≤1/(1+|(m j:ℝ)|)^2 by positivity)
    (fun j _ _ => coordinate_le_one (m j))
  simpa only [Finset.prod_singleton,weight] using hh

lemma weight_le_one (m : Fin 3 → ℤ) : weight m≤1 :=
  (weight_le_coordinate m 0).trans (coordinate_le_one (m 0))

/-- One coordinate outside the cube pays two extra powers while leaving a summable weight. -/
lemma squared_weight_tail {R : ℝ} (hR : 0<R) {m : Fin 3 → ℤ} (hm : m∉box R) :
    (weight m)^2≤R⁻¹^2*weight m := by
  obtain ⟨i,hi⟩ := not_mem_box.mp hm
  have hh : weight m≤R⁻¹^2 := by
    apply (weight_le_coordinate m i).trans
    rw [inv_pow,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hi,hR,sq_nonneg (1+|(m i:ℝ)|-R)])
  simpa only [sq] using mul_le_mul_of_nonneg_right hh (weight_pos m).le

/-- Literal complement of the finite cube. -/
def tail (R : ℝ) (f : (Fin 3 → ℤ) → ℂ) (m : Fin 3 → ℤ) : ℂ :=
  if m∈box R then 0 else f m

lemma summable_norm {f : (Fin 3 → ℤ) → ℂ} {A : ℝ} (hA : 0≤A)
    (hf : ∀m,‖f m‖≤A*(weight m)^2) : Summable (fun m => ‖f m‖) := by
  apply (summable_weight.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) 
  intro m
  exact (hf m).trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [weight_le_one m,(weight_pos m).le] : (weight m)^2≤weight m) hA)

lemma summable_norm_tail {f : (Fin 3 → ℤ) → ℂ} (hf : Summable (fun m => ‖f m‖)) (R : ℝ) :
    Summable (fun m => ‖tail R f m‖) := by
  refine (hf.indicator (↑(box R) : Set (Fin 3 → ℤ))ᶜ).congr (fun m => ?_)
  simp only [tail,Set.indicator,Set.mem_compl_iff,Finset.mem_coe]
  split_ifs <;> simp_all

lemma decomposition {f : (Fin 3 → ℤ) → ℂ} (hf : Summable f) (R : ℝ) :
    (∑'m,f m)=(∑m∈box R,f m)+(∑'m,tail R f m) := by
  rw [← hf.sum_add_tsum_compl (s := box R),tsum_subtype]
  simp only [tail,Set.indicator,Set.mem_compl_iff,Finset.mem_coe,ite_not]

lemma sum_norm_tail_le {f : (Fin 3 → ℤ) → ℂ} {A R : ℝ} (hA : 0≤A) (hR : 0<R)
    (hf : ∀m,‖f m‖≤A*(weight m)^2) :
    (∑'m,‖tail R f m‖)≤A*R⁻¹^2*(∑'m,weight m) := by
  have hs := summable_norm_tail (summable_norm hA hf) R
  have hm := summable_weight.mul_left (A*R⁻¹^2)
  calc
    _ ≤ ∑'m,A*R⁻¹^2*weight m := hs.tsum_le_tsum (fun m => ?_) hm
    _ = _ := summable_weight.tsum_mul_left _
  unfold tail
  split_ifs with h
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (weight_pos m).le
  · exact (hf m).trans ((mul_le_mul_of_nonneg_left (squared_weight_tail hR h) hA).trans_eq (by ring))

end DirichletWeylBound.FrequencyLatticeTail
