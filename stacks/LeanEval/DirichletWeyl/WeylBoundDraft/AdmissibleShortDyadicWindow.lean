module
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailMajorant
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicWindow
open DyadicTailSummation DyadicTailMajorant

@[expose] def cutoff (Q : ℝ) : ℕ := ⌈Q^3⌉₊+1
@[expose] def box (Q : ℝ) : Finset Index := (Finset.range (cutoff Q)).product
  (((Finset.range (cutoff Q)).product (Finset.range (cutoff Q))).product (Finset.range (cutoff Q)))
@[expose] def good (Q : ℝ) : Finset Index := by classical exact (box Q).filter (fun v => ¬bad Q 1 v)

lemma inside_bounds {Q : ℝ} (hQ : 2≤Q) {v : Index} (hv : ¬bad Q 1 v) :
    ((v.1+1:ℕ):ℝ)≤Q^3 ∧ (2:ℝ)^v.2.1.1≤Q^3 ∧ (2:ℝ)^v.2.1.2≤Q^3 ∧ (2:ℝ)^v.2.2≤Q^3 := by
  have h : (2:ℝ)^v.2.1.1≤Q^2 ∧ ((v.1+1:ℕ):ℝ)^2*2^v.2.1.2*2^v.2.2≤Q^3 := by
    simpa only [bad,DyadicTailDecay.outside,not_or,not_lt,show (1+1:ℝ)=2 by norm_num,
      show (2+1:ℝ)=3 by norm_num,Real.rpow_two,Real.rpow_ofNat] using hv
  have hd : (1:ℝ)≤(v.1+1:ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le v.1))
  have hy : (1:ℝ)≤2^v.2.1.2 := one_le_pow₀ (by norm_num)
  have hz : (1:ℝ)≤2^v.2.2 := one_le_pow₀ (by norm_num)
  have hd2 : (1:ℝ)≤((v.1+1:ℕ):ℝ)^2 := by nlinarith
  refine ⟨?_,h.1.trans (by nlinarith [sq_nonneg Q]),?_,?_⟩
  · calc
      _ ≤ ((v.1+1:ℕ):ℝ)^2 := by nlinarith
      _ ≤ ((v.1+1:ℕ):ℝ)^2*2^v.2.1.2*2^v.2.2 := by
        exact (le_mul_of_one_le_right (by positivity) hy).trans (le_mul_of_one_le_right (by positivity) hz)
      _ ≤ _ := h.2
  · calc
      _ ≤ ((v.1+1:ℕ):ℝ)^2*2^v.2.1.2 := le_mul_of_one_le_left (by positivity) hd2
      _ ≤ ((v.1+1:ℕ):ℝ)^2*2^v.2.1.2*2^v.2.2 := le_mul_of_one_le_right (by positivity) hz
      _ ≤ _ := h.2
  · exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hd2 hy)).trans h.2

lemma index_lt_cutoff {Q : ℝ} {n : ℕ} (hn : (2:ℝ)^n≤Q^3) : n<cutoff Q := by
  have h : (n:ℝ)≤Q^3 := (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le : (n:ℝ)≤(2:ℝ)^n).trans hn
  have hnc : (n:ℝ)≤(⌈Q^3⌉₊:ℝ) := h.trans (Nat.le_ceil _)
  have hn' : n≤⌈Q^3⌉₊ := by exact_mod_cast hnc
  exact Nat.lt_succ_of_le hn'

lemma mem_good {Q : ℝ} (hQ : 2≤Q) (v : Index) : v∈good Q ↔ ¬bad Q 1 v := by
  classical
  rw [good,Finset.mem_filter]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  obtain ⟨hd,hx,hy,hz⟩ := inside_bounds hQ hv
  simp only [box,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range]
  have hdc : ((v.1+1:ℕ):ℝ)≤(⌈Q^3⌉₊:ℝ) := hd.trans (Nat.le_ceil _)
  have hd' : v.1+1≤⌈Q^3⌉₊ := by exact_mod_cast hdc
  exact ⟨by unfold cutoff;omega,⟨⟨index_lt_cutoff hx,index_lt_cutoff hy⟩,index_lt_cutoff hz⟩⟩

lemma card_le {Q : ℝ} (hQ : 2≤Q) : ((good Q).card:ℝ)≤16*Q^12 := by
  classical
  have hQ3 : 0≤Q^3 := by positivity
  have hc : (cutoff Q:ℝ)≤2*Q^3 := by
    have hceil := Nat.ceil_lt_add_one hQ3
    have h2 : 2≤Q^3 := by nlinarith [sq_nonneg (Q-2)]
    simp only [cutoff,Nat.cast_add,Nat.cast_one]
    linarith
  have hcard := Finset.card_filter_le (s:=box Q) (p:=fun v => ¬bad Q 1 v)
  calc
    _ ≤ ((box Q).card:ℝ) := by exact_mod_cast hcard
    _ = (cutoff Q:ℝ)^4 := by simp only [box,Finset.product_eq_sprod,Finset.card_product,Finset.card_range,Nat.cast_mul];ring
    _ ≤ (2*Q^3)^4 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortDyadicWindow
