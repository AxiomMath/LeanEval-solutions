module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Root norms from power sums

If the power sums `∑ α_i^n` of finitely many complex numbers satisfy `‖∑ α_i^n‖ ≤ B R^n` for all `n`, then each `‖α_i‖ ≤ R` (`norm_le_of_power_sum_bound`).
-/

public section
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical

/-- A nontrivial point of the closed unit disk has uniformly bounded geometric partial sums. -/
theorem norm_geom_sum_le_of_norm_le_one {z : ℂ} (hz : ‖z‖≤1) (hz1 : z≠1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, z^n‖≤2/‖z-1‖ := by
  rw [geom_sum_eq hz1,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z^N-1‖ ≤ ‖z^N‖+‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1+1 := add_le_add (by simpa only [norm_pow] using pow_le_one₀ (norm_nonneg z) hz) (by simp)
    _ = 2 := by norm_num

/-- A finite family in the unit disk containing 1 cannot have geometrically decaying power sums.
The positive multiplicity of 1 prevents cancellation after summing in the power index. -/
theorem not_power_sums_geometrically_small {ι : Type*} [Fintype ι] (β : ι → ℂ)
    (hβ : ∀ i, ‖β i‖≤1) (hone : ∃ i, β i=1)
    {B ρ : ℝ} (hB : 0≤ B) (hρ0 : 0≤ρ) (hρ : ρ<1) :
    ¬(∀ n : ℕ, ‖∑ i, β i^n‖≤ B*ρ^n) := by
  classical
  intro hsum
  let s := Finset.univ.filter (fun i => β i=1)
  let t := Finset.univ.filter (fun i => β i≠1)
  let D : ℝ := ∑ i ∈ t, 2/‖β i-1‖
  have hs : 1≤ s.card := by
    obtain ⟨i,hi⟩ := hone
    exact Finset.one_le_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have htotal (N : ℕ) : ‖∑ n ∈ Finset.range N, ∑ i, β i^n‖≤ B/(1-ρ) := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, B*ρ^n := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hsum n))
      _ = B*(∑ n ∈ Finset.range N, ρ^n) := (Finset.mul_sum _ _ _).symm
      _ ≤ B*(1/(1-ρ)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        simpa only [Nat.Ico_zero_eq_range,pow_zero] using
          (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hρ0 hρ)
      _ = _ := by rw [mul_one_div]
  have hrest (N : ℕ) : ‖∑ i ∈ t, ∑ n ∈ Finset.range N, β i^n‖≤ D := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    exact norm_geom_sum_le_of_norm_le_one (hβ i) (Finset.mem_filter.mp hi).2 N
  have hsplit (N : ℕ) :
      ∑ n ∈ Finset.range N, ∑ i, β i^n =
        (s.card : ℂ)*(N : ℂ)+(∑ i ∈ t, ∑ n ∈ Finset.range N, β i^n) := by
    rw [Finset.sum_comm,←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => β i=1)]
    congr 1
    calc
      _ = ∑ _i ∈ s, (N : ℂ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [(Finset.mem_filter.mp hi).2,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      _ = _ := by simp [nsmul_eq_mul]
  have hN (N : ℕ) : (N : ℝ)≤ B/(1-ρ)+D := by
    have he : (s.card : ℂ)*(N : ℂ)=
        (∑ n ∈ Finset.range N, ∑ i, β i^n)-(∑ i ∈ t, ∑ n ∈ Finset.range N, β i^n) := by
      rw [hsplit]
      ring
    have hb : ‖(s.card : ℂ)*(N : ℂ)‖≤ B/(1-ρ)+D := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (htotal N) (hrest N))
    have hc : (1 : ℝ)≤ s.card := by exact_mod_cast hs
    have hn : (N : ℝ)≤(s.card : ℝ)*(N : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg N) hc
    exact hn.trans (by simpa only [norm_mul,Complex.norm_natCast] using hb)
  obtain ⟨N,hNbig⟩ := exists_nat_gt (B/(1-ρ)+D)
  exact (not_lt_of_ge (hN N)) hNbig

/-- A uniform exponential bound for all power sums bounds every complex root.
The finite indexing retains all multiplicities, and the radius may be zero. -/
theorem norm_le_of_power_sum_bound {ι : Type*} [Fintype ι] (α : ι → ℂ)
    {B R : ℝ} (hB : 0≤ B) (hR : 0≤ R)
    (hpower : ∀ n : ℕ, ‖∑ i, α i^n‖≤ B*R^n) : ∀ i, ‖α i‖≤ R := by
  classical
  intro i
  by_contra hi
  have hiR : R<‖α i‖ := lt_of_not_ge hi
  obtain ⟨i₀,_hi₀,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖α j‖)
    ⟨i,Finset.mem_univ i⟩
  have hmax' : ∀ j, ‖α j‖≤‖α i₀‖ := fun j => hmax j (Finset.mem_univ _)
  have hrR : R<‖α i₀‖ := hiR.trans_le (hmax' i)
  have hr : 0<‖α i₀‖ := hR.trans_lt hrR
  have ha : α i₀≠0 := norm_pos_iff.mp hr
  let β : ι → ℂ := fun j => α j/α i₀
  have hβ : ∀ j, ‖β j‖≤1 := by
    intro j
    dsimp [β]
    rw [norm_div,div_le_one hr]
    exact hmax' j
  have hβ₀ : β i₀=1 := div_self ha
  have hρ0 : 0≤ R/‖α i₀‖ := div_nonneg hR hr.le
  have hρ : R/‖α i₀‖<1 := (div_lt_one hr).mpr hrR
  apply not_power_sums_geometrically_small β hβ ⟨i₀,hβ₀⟩ hB hρ0 hρ
  intro n
  have he : (∑ j, β j^n)=(∑ j, α j^n)/(α i₀)^n := by
    simp only [β,div_pow]
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [he,norm_div,norm_pow]
  calc
    _ ≤ (B*R^n)/‖α i₀‖^n := div_le_div_of_nonneg_right (hpower n) (by positivity)
    _ = B*(R/‖α i₀‖)^n := by rw [div_pow,mul_div_assoc]

/-- Extension-field trace estimates need only positive powers; the zero-th power
is supplied by the finite number of roots, including repeated roots. -/
theorem norm_le_of_power_sum_bound_pos {ι : Type*} [Fintype ι] (α : ι → ℂ)
    {B R : ℝ} (hB : 0≤ B) (hR : 0≤ R)
    (hpower : ∀ n : ℕ, 0< n → ‖∑ i, α i^n‖≤ B*R^n) : ∀ i, ‖α i‖≤ R := by
  apply norm_le_of_power_sum_bound α (B := max B (Fintype.card ι : ℝ))
    (hB.trans (le_max_left _ _)) hR
  intro n
  cases n with
  | zero => simp
  | succ n =>
    exact (hpower (n+1) (Nat.succ_pos n)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR _))

end ChowlaAndTwinPrimeOverFqT
