module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SupportedZeroNumerology

/-- The two nonexceptional zero planes after the actual external `1/c` weight. -/
@[expose] def regular (q c R a b τ : ℝ) : ℝ :=
  4*R*τ*a*b/c^2 + 4*R^2*τ^2*(a+b)/(q*c)

/-- The first zero plane, which is present only at `r=1`, hence `c=q`. -/
@[expose] def exceptional (q V R a b τ : ℝ) : ℝ :=
  V/q^2*(1+2*R*τ/a)*(1+2*R*τ/b)

theorem coefficient_identity {q c R n a b τ : ℝ}
    (hq : q ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    n*a*b/(q^2*c^3) * ((2*c*R*τ/n)*q*((q+2*c*R*τ/a)+(q+2*c*R*τ/b))) =
      regular q c R a b τ := by
  unfold regular
  field_simp
  ring

theorem exceptional_identity {q R n a b τ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    n*a*b/(q^2*q^3) * (q*(q+2*q*R*τ/a)*(q+2*q*R*τ/b)) =
      exceptional q (n*a*b) R a b τ := by
  unfold exceptional
  field_simp

theorem regular_nonneg {q c R a b τ : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ) :
    0 ≤ regular q c R a b τ := by
  unfold regular
  positivity

/-- A dyadic modulus band contains at most `2C/q` positive complementary moduli. -/
theorem card_moduli_le (s : Finset ℕ) {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hs : ∀ r ∈ s, 0 < r ∧ q*r ≤ 2*C) : (s.card : ℝ) ≤ 2*C/q := by
  have hsub : s ⊆ Finset.Icc 1 ⌊2*C/q⌋₊ := by
    intro r hr
    rcases hs r hr with ⟨hr0,hrb⟩
    refine Finset.mem_Icc.mpr ⟨hr0,?_⟩
    exact (Nat.le_floor_iff (by positivity : 0 ≤ 2*C/q)).mpr ((le_div_iff₀ hq).mpr (by simpa [mul_comm] using hrb))
  by_cases hempty : s = ∅
  · subst s
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity
  · obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hC : 0 ≤ 2*C/q := le_trans (by positivity : (0:ℝ) ≤ r)
      ((le_div_iff₀ hq).mpr (by simpa [mul_comm] using (hs r hr).2))
    calc
      (s.card:ℝ) ≤ ((Finset.Icc 1 ⌊2*C/q⌋₊).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2*C/q⌋₊:ℝ) := by simp
      _ ≤ 2*C/q := Nat.floor_le hC

theorem regular_band {q c C R U a b τ : ℝ} (hq : 0 < q) (hC : 0 < C)
    (hc : C/2 ≤ c) (hR : 0 ≤ R) (hRU : R ≤ U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ) :
    regular q c R a b τ ≤ 16*U*τ*a*b/C^2 + 8*U^2*τ^2*(a+b)/(q*C) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hU : 0 ≤ U := hR.trans hRU
  unfold regular
  calc
    _ ≤ 4*U*τ*a*b/(C/2)^2 + 4*U^2*τ^2*(a+b)/(q*(C/2)) := by gcongr
    _ = _ := by ring

theorem sum_regular_band (s : Finset ℕ) {q C U a b τ : ℝ}
    (R : ℕ → ℝ) (hq : 0 < q) (hC : 0 < C)
    (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ q*r ∧ q*r ≤ 2*C)
    (hR : ∀ r ∈ s, 0 ≤ R r ∧ R r ≤ U) :
    (∑ r ∈ s, regular q (q*r) (R r) a b τ) ≤
      32*U*τ*a*b/(q*C) + 16*U^2*τ^2*(a+b)/q^2 := by
  have hcard := card_moduli_le s hq hC.le (fun r hr => ⟨(hs r hr).1,(hs r hr).2.2⟩)
  calc
    _ ≤ ∑ _r ∈ s, (16*U*τ*a*b/C^2 + 8*U^2*τ^2*(a+b)/(q*C)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact regular_band hq hC (hs r hr).2.1 (hR r hr).1 (hR r hr).2 ha hb hτ
    _ = (s.card:ℝ)*(16*U*τ*a*b/C^2 + 8*U^2*τ^2*(a+b)/(q*C)) := by simp [mul_add]
    _ ≤ (2*C/q)*(16*U*τ*a*b/C^2 + 8*U^2*τ^2*(a+b)/(q*C)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

theorem regular_sum_loss (s : Finset ℕ) {q C U a b τ B : ℝ}
    (R : ℕ → ℝ) (hq : 0 < q) (hC : q/2 ≤ C)
    (hU : 1 ≤ U) (ha : 1 ≤ a) (hb : 1 ≤ b) (hτ : 1 ≤ τ)
    (hB : a*b ≤ q^2*B)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ q*r ∧ q*r ≤ 2*C)
    (hR : ∀ r ∈ s, 0 ≤ R r ∧ R r ≤ U) :
    (∑ r ∈ s, regular q (q*r) (R r) a b τ) ≤ 96*U^2*τ^2*B := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hU0 : 0 ≤ U := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hab : 0 < a*b := by positivity
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_right (hab.le.trans hB) (sq_pos_of_pos hq)
  have hsum : a+b ≤ 2*(a*b) := by
    have h1 := mul_le_mul_of_nonneg_left hb ha0
    have h2 := mul_le_mul_of_nonneg_right ha hb0
    nlinarith
  have h1 : 32*U*τ*a*b/(q*C) ≤ 64*U*τ*B := by
    calc
      _ = 32*U*τ*(a*b)/(q*C) := by ring
      _ ≤ 32*U*τ*(q^2*B)/(q*(q/2)) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : 16*U^2*τ^2*(a+b)/q^2 ≤ 32*U^2*τ^2*B := by
    calc
      _ ≤ 16*U^2*τ^2*(2*(q^2*B))/q^2 := by gcongr; exact hsum.trans (by gcongr)
      _ = _ := by field_simp; ring
  have hmul : 1 ≤ U*τ := by nlinarith [mul_le_mul hU hτ (by norm_num : (0:ℝ) ≤ 1) hU0]
  have hsq : U*τ ≤ U^2*τ^2 := by nlinarith [mul_le_mul_of_nonneg_left hmul (mul_nonneg hU0 hτ0)]
  calc
    _ ≤ 32*U*τ*a*b/(q*C) + 16*U^2*τ^2*(a+b)/q^2 :=
      sum_regular_band s R hq hC0 hU0 ha0 hb0 hτ0 hs hR
    _ ≤ 64*U*τ*B + 32*U^2*τ^2*B := add_le_add h1 h2
    _ = 64*(U*τ)*B + 32*U^2*τ^2*B := by ring
    _ ≤ 64*(U^2*τ^2)*B + 32*U^2*τ^2*B := by gcongr
    _ = _ := by ring

theorem exceptional_le {q V R U a b τ Z : ℝ} (hq : 0 < q)
    (hV : 0 ≤ V) (hVZ : V/q^2 ≤ Z) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hU : 1 ≤ U) (ha : 1 ≤ a) (hb : 1 ≤ b) (hτ : 1 ≤ τ) :
    exceptional q V R a b τ ≤ 9*Z*U^2*τ^2 := by
  have hU0 : 0 ≤ U := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hZ : 0 ≤ Z := (by positivity : 0 ≤ V/q^2).trans hVZ
  have hmul : 1 ≤ U*τ := by nlinarith [mul_le_mul hU hτ (by norm_num : (0:ℝ) ≤ 1) hU0]
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have h1 : 1+2*R*τ/a ≤ 3*U*τ := by
    have hd : 2*R*τ/a ≤ 2*U*τ/1 := by gcongr
    simp only [div_one] at hd
    nlinarith
  have h2 : 1+2*R*τ/b ≤ 3*U*τ := by
    have hd : 2*R*τ/b ≤ 2*U*τ/1 := by gcongr
    simp only [div_one] at hd
    nlinarith
  unfold exceptional
  calc
    _ ≤ Z*(3*U*τ)*(3*U*τ) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.SupportedZeroNumerology
