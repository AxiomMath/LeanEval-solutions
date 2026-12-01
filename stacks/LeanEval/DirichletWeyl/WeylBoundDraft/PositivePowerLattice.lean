module
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.PositivePowerLattice

abbrev Primal := ℕ+ × (Fin 3 → ℕ+)
abbrev Index := ℕ+ × Primal

@[expose] def coordinate (a : ℝ) (n : ℕ+) : ℝ := (n:ℝ)^(-a)
@[expose] def primal (b : ℝ) (v : Primal) : ℝ := coordinate b v.1 * ∏i,coordinate b (v.2 i)
@[expose] def weight (a b : ℝ) (v : Index) : ℝ := coordinate a v.1 * primal b v.2

lemma coordinate_pos (a : ℝ) (n : ℕ+) : 0<coordinate a n := by unfold coordinate;positivity
lemma primal_pos (b : ℝ) (v : Primal) : 0<primal b v := by
  exact mul_pos (coordinate_pos _ _) (Finset.prod_pos (fun i _ => coordinate_pos _ _))
lemma weight_pos (a b : ℝ) (v : Index) : 0<weight a b v :=
  mul_pos (coordinate_pos _ _) (primal_pos _ _)

lemma summable_coordinate {a : ℝ} (ha : 1<a) : Summable (coordinate a) := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-a)) := Real.summable_nat_rpow.mpr (by linarith)
  exact h.comp_injective Subtype.val_injective

lemma summable_primal {b : ℝ} (hb : 1<b) : Summable (primal b) := by
  have h := summable_coordinate hb
  have h0 := fun n => (coordinate_pos b n).le
  have h2 := h.mul_of_nonneg h h0 h0
  have h3 := h.mul_of_nonneg h2 h0 (fun n => mul_nonneg (h0 n.1) (h0 n.2))
  have h4 := h.mul_of_nonneg h3 h0 (fun n => mul_nonneg (h0 n.1) (mul_nonneg (h0 n.2.1) (h0 n.2.2)))
  have hi : Function.Injective (fun v : Primal => (v.1,v.2 0,v.2 1,v.2 2)) := by
    intro v w he
    apply Prod.ext
    · exact congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.1) he
    apply funext
    intro i
    have h0 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.1) he
    have h1 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.2.1) he
    have h2 := congrArg (fun p : ℕ+ × ℕ+ × ℕ+ × ℕ+ => p.2.2.2) he
    fin_cases i <;> assumption
  change Summable (fun v : Primal => primal b v)
  simpa only [Function.comp_def,primal,Fin.prod_univ_three,mul_assoc] using h4.comp_injective hi

lemma summable_weight {a b : ℝ} (ha : 1<a) (hb : 1<b) : Summable (weight a b) :=
  (summable_coordinate ha).mul_of_nonneg (summable_primal hb)
    (fun n => (coordinate_pos a n).le) (fun v => (primal_pos b v).le)

/-- A strict positive loss in the modulus exponent supplies a tail on the full five-variable lattice. -/
lemma weight_tail {a b δ R : ℝ} (hR : 0<R) (hδ : 0≤δ) {v : Index} (hv : R<(v.1:ℝ)) :
    weight (a+δ) b v≤R^(-δ)*weight a b v := by
  have hn : (0:ℝ)<v.1 := by positivity
  have he : coordinate (a+δ) v.1=coordinate a v.1*(v.1:ℝ)^(-δ) := by
    unfold coordinate
    rw [neg_add,Real.rpow_add hn]
  unfold weight
  rw [he]
  have hp := Real.rpow_le_rpow_of_nonpos hR hv.le (neg_nonpos.mpr hδ)
  calc
    _ ≤ (coordinate a v.1*R^(-δ))*primal b v.2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (coordinate_pos _ _).le) (primal_pos _ _).le
    _ = _ := by ring

@[expose] def tail (R : ℝ) (f : Index → ℂ) (v : Index) : ℂ := if R<(v.1:ℝ) then f v else 0

lemma summable_norm {a b H : ℝ} (ha : 1<a) (hb : 1<b) (f : Index → ℂ)
    (hf : ∀v,‖f v‖≤H*weight a b v) : Summable (fun v => ‖f v‖) :=
  ((summable_weight ha hb).mul_left H).of_nonneg_of_le (fun _ => norm_nonneg _) hf

lemma norm_tail_le {a b δ H R : ℝ} (ha : 1<a) (hb : 1<b) (hδ : 0≤δ)
    (hH : 0≤H) (hR : 0<R) (f : Index → ℂ)
    (hf : ∀v,‖f v‖≤H*weight (a+δ) b v) :
    Summable (fun v => ‖tail R f v‖) ∧
    (∑'v,‖tail R f v‖)≤H*R^(-δ)*(∑'v,weight a b v) := by
  have hm := (summable_weight ha hb).mul_left (H*R^(-δ))
  have hbound (v : Index) : ‖tail R f v‖≤H*R^(-δ)*weight a b v := by
    unfold tail
    split_ifs with hv
    · exact (hf v).trans ((mul_le_mul_of_nonneg_left (weight_tail hR hδ hv) hH).trans_eq (by ring))
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg hH (Real.rpow_nonneg hR.le _)) (weight_pos _ _ _).le
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑'v,H*R^(-δ)*weight a b v := hs.tsum_le_tsum hbound hm
    _ = _ := (summable_weight ha hb).tsum_mul_left _

/-- The actual difference from restriction to the bounded modulus range. -/
lemma norm_tsum_sub_restriction_le {a b δ H R : ℝ} (ha : 1<a) (hb : 1<b) (hδ : 0≤δ)
    (hH : 0≤H) (hR : 0<R) (f : Index → ℂ)
    (hf : ∀v,‖f v‖≤H*weight (a+δ) b v) :
    ‖(∑'v,f v)-(∑'v,if (v.1:ℝ)≤R then f v else 0)‖≤
      H*R^(-δ)*(∑'v,weight a b v) := by
  have ha' : 1<a+δ := by linarith
  have hs := (summable_norm ha' hb f hf).of_norm
  have hr := hs.indicator {v : Index | (v.1:ℝ)≤R}
  have ht := norm_tail_le ha hb hδ hH hR f hf
  have he (v : Index) : f v-(if (v.1:ℝ)≤R then f v else 0)=tail R f v := by
    by_cases h : (v.1:ℝ)≤R
    · simp [tail,h,not_lt.mpr h]
    · simp [tail,h,lt_of_not_ge h]
  change ‖(∑'v,f v)-(∑'v,({v : Index | (v.1:ℝ)≤R}.indicator f) v)‖≤_
  rw [← hs.tsum_sub hr]
  simp only [Set.indicator,Set.mem_ofPred_eq,he]
  exact (norm_tsum_le_tsum_norm ht.1).trans ht.2

/-- A fixed polynomial majorant gives an arbitrary saving at a fixed power cutoff. -/
theorem exists_cutoff {a b δ : ℝ} (ha : 1<a) (hb : 1<b) (hδ : 0<δ)
    (E B : ℝ) (H : ℝ) (hH : 0<H) :
    ∃M : ℕ,∃K : ℝ,0<K ∧ ∀q : ℝ,1≤q → ∀f : Index → ℂ,
      (∀v,‖f v‖≤H*q^E*weight (a+δ) b v) →
      Summable (fun v => ‖f v‖) ∧
      (∑'v,‖tail (q^M) f v‖)≤K*q^(-B) ∧
      ‖(∑'v,f v)-(∑'v,if (v.1:ℝ)≤q^M then f v else 0)‖≤K*q^(-B) := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((E+B)/δ)
  have horder : E-(M:ℝ)*δ≤-B := by
    have h := (div_le_iff₀ hδ).mp hM
    linarith
  let S : ℝ := ∑'v,weight a b v
  have hS : 0≤S := tsum_nonneg (fun v => (weight_pos _ _ _).le)
  refine ⟨M,H*(S+1),by positivity,?_⟩
  intro q hq f hf
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hHq : 0≤H*q^E := by positivity
  have hR : 0<q^M := pow_pos hq0 M
  have ht := norm_tail_le ha hb hδ.le hHq hR f hf
  have he : H*q^E*(q^M)^(-δ)*S≤H*(S+1)*q^(-B) := by
    have hp : q^E*(q^M)^(-δ)=q^(E-(M:ℝ)*δ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hq0.le,← Real.rpow_add hq0]
      congr 1
      ring
    calc
      _ = (H*S)*(q^E*(q^M)^(-δ)) := by ring
      _ = (H*S)*q^(E-(M:ℝ)*δ) := by rw [hp]
      _ ≤ (H*S)*q^(-B) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq horder) (by positivity)
      _ ≤ _ := by gcongr;linarith
  exact ⟨summable_norm (by linarith) hb f hf,ht.2.trans he,
    (norm_tsum_sub_restriction_le ha hb hδ.le hHq hR f hf).trans he⟩

end DirichletWeylBound.PositivePowerLattice
