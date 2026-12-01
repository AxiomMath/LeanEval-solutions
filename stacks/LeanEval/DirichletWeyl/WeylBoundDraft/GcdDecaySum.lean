module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GcdFrequencySum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GcdDecaySum

open Finset GcdFrequencySum

def decay (a x : ℝ) : ℝ := (1+a*x)⁻¹^2

theorem decay_nonneg (a x : ℝ) : 0 ≤ decay a x := sq_nonneg _

/-- A positive rational kernel is bounded by an exact telescoping difference. -/
theorem decay_step {a : ℝ} (ha : 0 < a) (n : ℕ) :
    decay a (n+1) ≤ a⁻¹*((1+a*n)⁻¹-(1+a*(n+1))⁻¹) := by
  have h0 : 0 < 1+a*(n:ℝ) := by positivity
  have h1 : 0 < 1+a*((n:ℝ)+1) := by positivity
  have he : a⁻¹*((1+a*n)⁻¹-(1+a*(n+1))⁻¹) = (1+a*n)⁻¹*(1+a*(n+1))⁻¹ := by
    field_simp
    ring
  rw [he]
  unfold decay
  have hi : (1+a*((n:ℝ)+1))⁻¹ ≤ (1+a*(n:ℝ))⁻¹ := by
    apply inv_anti₀ h0
    nlinarith
  nlinarith [inv_pos.mpr h1]

theorem sum_decay_positive {a : ℝ} (ha : 0 < a) (M : ℕ) :
    (∑ m ∈ Ioc 0 M, decay a m) ≤ a⁻¹*(1-(1+a*M)⁻¹) := by
  induction M with
  | zero => simp [decay]
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le M)]
    have hs := decay_step ha M
    push_cast at *
    linarith

theorem sum_decay_positive_le {a : ℝ} (ha : 0 < a) (M : ℕ) :
    (∑ m ∈ Ioc 0 M, decay a m) ≤ a⁻¹ := by
  apply (sum_decay_positive ha M).trans
  have hi : 0 ≤ (1+a*(M:ℝ))⁻¹ := by positivity
  nlinarith [inv_pos.mpr ha]

/-- Exact reindexing of positive multiples inside a finite frequency interval. -/
theorem sum_filter_dvd (M d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 M).filter (fun m => d ∣ m), f m) = ∑ k ∈ Ioc 0 (M/d), f (d*k) := by
  apply sum_bij (fun m _ => m/d)
  · intro m hm
    obtain ⟨hm,hdiv⟩ := mem_filter.mp hm
    obtain ⟨hm0,hmM⟩ := mem_Ioc.mp hm
    apply mem_Ioc.mpr
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd hm0 hdiv) hd
    · exact Nat.div_le_div_right hmM
  · intro a ha b hb he
    have hda := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hdb := Nat.mul_div_cancel' (mem_filter.mp hb).2
    rw [he] at hda
    omega
  · intro k hk
    obtain ⟨hk0,hkM⟩ := mem_Ioc.mp hk
    refine ⟨d*k,?_,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hk0,?_⟩,dvd_mul_right d k⟩
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkM
    · simp [hd]
  · intro m hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]

/-- Weighted gcd summation costs only the divisor count and the reciprocal decay scale. -/
theorem sum_gcd_decay_positive (q M : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∑ m ∈ Ioc 0 M, (m.gcd q : ℝ)*decay a m) ≤ a⁻¹*q.divisors.card := by
  have he : (∑ m ∈ Ioc 0 M, (m.gcd q : ℝ)*decay a m) =
      ∑ d ∈ q.divisors, (d.totient : ℝ)*∑ m ∈ (Ioc 0 M).filter (fun m => d ∣ m), decay a m := by
    calc
      _ = ∑ m ∈ Ioc 0 M, ∑ d ∈ q.divisors, if d ∣ m then (d.totient:ℝ)*decay a m else 0 := by
        apply sum_congr rfl
        intro m _
        rw [← Nat.sum_totient (m.gcd q),Nat.cast_sum,gcd_divisors_eq hq,sum_filter,sum_mul]
        apply sum_congr rfl
        intro d _
        split_ifs <;> simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [he]
  calc
    _ ≤ ∑ _d ∈ q.divisors, a⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hdR : (0:ℝ) < d := by exact_mod_cast hd0
      rw [sum_filter_dvd M d hd0]
      have heq (k : ℕ) : decay a ((d*k:ℕ):ℝ) = decay (a*d) k := by
        unfold decay
        push_cast
        ring
      simp_rw [heq]
      apply (mul_le_mul_of_nonneg_left (sum_decay_positive_le (mul_pos ha hdR) (M/d)) (Nat.cast_nonneg d.totient)).trans
      have hphi : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      calc
        _ ≤ (d:ℝ)*(a*d)⁻¹ := mul_le_mul_of_nonneg_right hphi (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp [mul_comm]

def signedWeight (q : ℕ) (a : ℝ) (m : ℤ) : ℝ :=
  (m.natAbs.gcd q : ℝ)*decay a |(m:ℝ)|

theorem signedWeight_nonneg (q : ℕ) (a : ℝ) (m : ℤ) : 0 ≤ signedWeight q a m :=
  mul_nonneg (Nat.cast_nonneg _) (decay_nonneg _ _)

theorem sum_gcd_decay_signed (q M : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∑ m ∈ signedBox M, signedWeight q a m) ≤ q+2*a⁻¹*q.divisors.card := by
  have hcast : (∑ m ∈ (Ioc 0 M).image (fun n : ℕ => (n : ℤ)), signedWeight q a m) =
      ∑ m ∈ Ioc 0 M, (m.gcd q : ℝ)*decay a m := by
    rw [sum_image]
    · simp [signedWeight]
    · intro x _ y _ h; dsimp at h; exact_mod_cast h
  have hneg : (∑ m ∈ (Ioc 0 M).image (fun n : ℕ => -(n : ℤ)), signedWeight q a m) =
      ∑ m ∈ Ioc 0 M, (m.gcd q : ℝ)*decay a m := by
    rw [sum_image]
    · simp [signedWeight]
    · intro x _ y _ h; have := neg_injective h; exact_mod_cast this
  have hz : (0:ℤ) ∉ (Ioc 0 M).image (fun n : ℕ => (n : ℤ)) ∪
      (Ioc 0 M).image (fun n : ℕ => -(n : ℤ)) := by simp
  have hd : Disjoint ((Ioc 0 M).image (fun n : ℕ => (n : ℤ)))
      ((Ioc 0 M).image (fun n : ℕ => -(n : ℤ))) := by
    apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨y,hy,he⟩ := mem_image.mp hn
    have hx0 := (mem_Ioc.mp hx).1
    have hy0 := (mem_Ioc.mp hy).1
    omega
  rw [signedBox,sum_insert hz,sum_union hd,hcast,hneg]
  have he : signedWeight q a 0 = q := by simp [signedWeight,decay]
  rw [he]
  have h := sum_gcd_decay_positive q M hq ha
  linarith

theorem finite_sum_gcd_decay_le (q : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) (s : Finset ℤ) :
    (∑ m ∈ s, signedWeight q a m) ≤ q+2*a⁻¹*q.divisors.card := by
  let M : ℕ := s.sup Int.natAbs
  have hsub : s ⊆ signedBox M := by
    intro m hm
    rw [mem_signedBox]
    have hb : m.natAbs ≤ M := Finset.le_sup hm
    calc
      |m| = (m.natAbs:ℤ) := (Int.natCast_natAbs m).symm
      _ ≤ M := by exact_mod_cast hb
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => signedWeight_nonneg q a m)).trans
    (sum_gcd_decay_signed q M hq ha)

/-- The full signed gcd/decay series converges, with the exact isolated cost q at zero. -/
theorem summable_gcd_decay (q : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    Summable (signedWeight q a) :=
  summable_of_sum_le (fun m => signedWeight_nonneg q a m) (finite_sum_gcd_decay_le q hq ha)

theorem tsum_gcd_decay_le (q : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∑' m : ℤ, signedWeight q a m) ≤ q+2*a⁻¹*q.divisors.card :=
  Real.tsum_le_of_sum_le (fun m => signedWeight_nonneg q a m) (finite_sum_gcd_decay_le q hq ha)

end DirichletWeylBound.GcdDecaySum
