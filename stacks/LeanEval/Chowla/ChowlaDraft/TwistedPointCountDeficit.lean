module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Finite weighted deficits turn one-sided point-count estimates into character cancellation. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical

/-- A mean-zero weight sees only deficits below a common upper bound. -/
theorem norm_weighted_count_le_total_deficit {G : Type*} [Fintype G]
    (w : G → ℂ) (N : G → ℝ) (hw0 : ∑ g, w g = 0) (hw : ∀ g, ‖w g‖≤1)
    {M : ℝ} (hupper : ∀ g, N g≤ M) :
    ‖∑ g, w g*(N g : ℂ)‖ ≤ ∑ g, (M-N g) := by
  have he : (∑ g, w g*(N g : ℂ)) = -∑ g, w g*((M-N g : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib,
      ←Finset.sum_mul,hw0,zero_mul,zero_sub,neg_neg]
  rw [he,norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro g _
  have hdef : 0≤ M-N g := sub_nonneg.mpr (hupper g)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hdef]
  exact (mul_le_mul_of_nonneg_right (hw g) hdef).trans_eq (one_mul _)

/-- Exact total counts normalize the deficit bound without losing a group-cardinality factor. -/
theorem norm_normalized_weighted_count_le_deficit {G : Type*} [Fintype G] [Nonempty G]
    (w : G → ℂ) (N : G → ℝ) (hw0 : ∑ g, w g = 0) (hw : ∀ g, ‖w g‖≤1)
    {M U : ℝ} (htotal : ∑ g, N g = (Fintype.card G : ℝ)*U)
    (hupper : ∀ g, N g≤ M) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, w g*(N g : ℂ))‖ ≤ M-U := by
  have hc : 0<(Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := norm_weighted_count_le_total_deficit w N hw0 hw hupper
  have hdef : (∑ g, (M-N g)) = (Fintype.card G : ℝ)*(M-U) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,htotal]
    ring
  rw [hdef] at h
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹*((Fintype.card G : ℝ)*(M-U)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
    _ = M-U := by rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

/-- Natural point counts and natural base cardinality fit the same exact normalization. -/
theorem norm_normalized_weighted_nat_count_le_deficit {G : Type*} [Fintype G] [Nonempty G]
    (w : G → ℂ) (N : G → ℕ) (hw0 : ∑ g, w g = 0) (hw : ∀ g, ‖w g‖≤1)
    {M : ℝ} {U : ℕ} (htotal : ∑ g, N g = Fintype.card G*U)
    (hupper : ∀ g, (N g : ℝ)≤ M) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, w g*(N g : ℂ))‖ ≤ M-U := by
  have htotal' : (∑ g, (N g : ℝ)) = (Fintype.card G : ℝ)*(U : ℝ) := by exact_mod_cast htotal
  simpa only [Complex.ofReal_natCast] using
    norm_normalized_weighted_count_le_deficit w (fun g => (N g : ℝ)) hw0 hw htotal' hupper

/-- An upper count Q+c sqrtQ and loss at most d from Q give the sharper additive error. -/
theorem norm_normalized_weighted_count_le_sqrt_add {G : Type*} [Fintype G] [Nonempty G]
    (w : G → ℂ) (N : G → ℝ) (hw0 : ∑ g, w g = 0) (hw : ∀ g, ‖w g‖≤1)
    {Q c d U : ℝ} (htotal : ∑ g, N g = (Fintype.card G : ℝ)*U)
    (hupper : ∀ g, N g≤ Q+c*Real.sqrt Q) (hU : Q-d≤ U) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, w g*(N g : ℂ))‖ ≤ c*Real.sqrt Q+d := by
  apply (norm_normalized_weighted_count_le_deficit w N hw0 hw htotal hupper).trans
  linarith

/-- For Q≥1, the boundary loss can be absorbed into the fixed square-root coefficient. -/
theorem norm_normalized_weighted_count_le_sqrt {G : Type*} [Fintype G] [Nonempty G]
    (w : G → ℂ) (N : G → ℝ) (hw0 : ∑ g, w g = 0) (hw : ∀ g, ‖w g‖≤1)
    {Q c d U : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (htotal : ∑ g, N g = (Fintype.card G : ℝ)*U)
    (hupper : ∀ g, N g≤ Q+c*Real.sqrt Q) (hU : Q-d≤ U) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, w g*(N g : ℂ))‖ ≤ (c+d)*Real.sqrt Q := by
  apply (norm_normalized_weighted_count_le_sqrt_add w N hw0 hw htotal hupper hU).trans
  have hsq : 1≤ Real.sqrt Q := Real.one_le_sqrt.mpr hQ
  have hd' : d≤ d*Real.sqrt Q := le_mul_of_one_le_right hd hsq
  nlinarith

/-- Finite-group complex character values have unit norm. -/
theorem norm_finite_group_complex_character {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (g : G) : ‖χ g‖=1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) _ (Nat.ne_of_gt Fintype.card_pos)
  rw [←map_pow,pow_card_eq_one,map_one]

/-- Orthogonality for a nonprincipal complex character of an arbitrary finite group. -/
theorem sum_finite_group_complex_character_eq_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (hχ : χ≠1) : (∑ g, χ g)=0 := by
  obtain ⟨g,hg⟩ : ∃ g, χ g≠1 := by
    by_contra hn
    apply hχ
    ext g
    simpa only [not_exists,not_not,MonoidHom.one_apply] using (not_exists.mp hn g)
  have hperm : (∑ x, χ (g*x)) = ∑ x, χ x := Equiv.sum_comp (Equiv.mulLeft g) χ
  simp only [map_mul,←Finset.mul_sum] at hperm
  have hz : (χ g-1)*(∑ x, χ x)=0 := by rw [sub_mul,hperm,one_mul,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)

/-- A nonprincipal finite-group character converts one-sided counts into the exact deficit bound. -/
theorem norm_normalized_character_count_le_deficit {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (hχ : χ≠1) (N : G → ℝ) {M U : ℝ}
    (htotal : ∑ g, N g = (Fintype.card G : ℝ)*U) (hupper : ∀ g, N g≤ M) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, χ g*(N g : ℂ))‖ ≤ M-U :=
  norm_normalized_weighted_count_le_deficit χ N (sum_finite_group_complex_character_eq_zero χ hχ)
    (fun g => (norm_finite_group_complex_character χ g).le) htotal hupper

/-- Uniform one-sided square-root point counts imply a square-root character bound. -/
theorem norm_normalized_character_count_le_sqrt {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (hχ : χ≠1) (N : G → ℝ) {Q c d U : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (htotal : ∑ g, N g = (Fintype.card G : ℝ)*U)
    (hupper : ∀ g, N g≤ Q+c*Real.sqrt Q) (hU : Q-d≤ U) :
    ‖(Fintype.card G : ℂ)⁻¹*(∑ g, χ g*(N g : ℂ))‖ ≤ (c+d)*Real.sqrt Q :=
  norm_normalized_weighted_count_le_sqrt χ N (sum_finite_group_complex_character_eq_zero χ hχ)
    (fun g => (norm_finite_group_complex_character χ g).le) hQ hd htotal hupper hU

end ChowlaAndTwinPrimeOverFqT
