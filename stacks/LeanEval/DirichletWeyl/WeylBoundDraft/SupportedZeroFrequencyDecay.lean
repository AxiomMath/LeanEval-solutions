module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroFrequencyDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SupportedZeroFrequencyDecay
open GcdDecaySum ZeroFrequencyDecay

def nonzeroWeight (q : ℕ) (a : ℝ) (m : ℤ) : ℝ := if m=0 then 0 else signedWeight q a m

def nonzeroMass (q : ℕ) (a : ℝ) : ℝ := 2*a⁻¹*q.divisors.card

theorem nonzeroWeight_nonneg (q : ℕ) (a : ℝ) (m : ℤ) : 0 ≤ nonzeroWeight q a m := by
  unfold nonzeroWeight
  split_ifs
  · rfl
  · exact signedWeight_nonneg _ _ _

theorem nonzeroMass_nonneg (q : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ nonzeroMass q a := by
  unfold nonzeroMass
  positivity

theorem summable_nonzeroWeight (q : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    Summable (nonzeroWeight q a) := by
  apply Summable.of_nonneg_of_le (nonzeroWeight_nonneg q a) _ (summable_gcd_decay q hq ha)
  intro m
  unfold nonzeroWeight
  split_ifs
  · exact signedWeight_nonneg _ _ _
  · rfl

theorem tsum_nonzeroWeight_le (q : ℕ) (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∑' m, nonzeroWeight q a m) ≤ nonzeroMass q a := by
  have he := (summable_gcd_decay q hq ha).tsum_eq_add_tsum_ite (0:ℤ)
  have hz : signedWeight q a 0 = q := by simp [signedWeight,decay]
  rw [hz] at he
  change (∑' m, signedWeight q a m) = q+∑' m, nonzeroWeight q a m at he
  have h := tsum_gcd_decay_le q hq ha
  unfold nonzeroMass
  linarith

def supportedWeight (q r : ℕ) (a b c : ℝ) (m : Frequency) : ℝ :=
  if m.1*m.2.1*m.2.2=0 ∧ m.1.natAbs.Coprime r then
    product (signedWeight q a) (signedWeight q b) (signedWeight q c) m else 0

def majorant (q r : ℕ) (a b c : ℝ) (m : Frequency) : ℝ :=
  product (nonzeroWeight q a) (atom q) (signedWeight q c) m +
  product (nonzeroWeight q a) (signedWeight q b) (atom q) m +
  if r=1 then product (atom q) (signedWeight q b) (signedWeight q c) m else 0

def bound (q r : ℕ) (a b c : ℝ) : ℝ :=
  nonzeroMass q a*q*(mass q b+mass q c) +
    if r=1 then q*mass q b*mass q c else 0

theorem supportedWeight_nonneg (q r : ℕ) (a b c : ℝ) (m : Frequency) :
    0 ≤ supportedWeight q r a b c m := by
  unfold supportedWeight product
  split_ifs
  · exact mul_nonneg (signedWeight_nonneg _ _ _) (mul_nonneg (signedWeight_nonneg _ _ _) (signedWeight_nonneg _ _ _))
  · rfl

theorem majorant_nonneg (q r : ℕ) (a b c : ℝ) (m : Frequency) :
    0 ≤ majorant q r a b c m := by
  have h1 := nonzeroWeight_nonneg q a m.1
  have h2 := signedWeight_nonneg q b m.2.1
  have h3 := signedWeight_nonneg q c m.2.2
  unfold majorant product atom
  split_ifs <;> positivity

/-- The first zero-coordinate plane is present only at complementary modulus one. -/
theorem supportedWeight_le_majorant (q r : ℕ) (a b c : ℝ) (m : Frequency) :
    supportedWeight q r a b c m ≤ majorant q r a b c m := by
  obtain ⟨m1,m2,m3⟩ := m
  unfold supportedWeight
  split_ifs with h
  · obtain ⟨hp,hcop⟩ := h
    by_cases h1 : m1=0
    · subst m1
      have hr : r=1 := by simpa using hcop
      subst r
      simp [majorant,product,atom,nonzeroWeight,signedWeight,decay]
    · have hor : m2=0 ∨ m3=0 := by simpa [mul_eq_zero,h1] using hp
      rcases hor with h2 | h3
      · by_cases h3 : m3=0 <;> simp [majorant,product,atom,nonzeroWeight,h1,h2,h3,signedWeight,decay]
        positivity
      · by_cases h2 : m2=0 <;> simp [majorant,product,atom,nonzeroWeight,h1,h2,h3,signedWeight,decay]
        positivity
  · exact majorant_nonneg q r a b c (m1,m2,m3)

theorem summable_majorant (q r : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Summable (majorant q r a b c) := by
  have h1 := (summable_nonzeroWeight q hq ha).hasSum
  have h2 := (summable_gcd_decay q hq hb).hasSum
  have h3 := (summable_gcd_decay q hq hc).hasSum
  have hz : HasSum (atom q) (q:ℝ) := hasSum_ite_eq (0:ℤ) (q:ℝ)
  have h12 := (hasSum_product h1 hz h3).summable.add (hasSum_product h1 h2 hz).summable
  unfold majorant
  by_cases hr : r=1
  · simpa only [hr,ite_true] using h12.add (hasSum_product hz h2 h3).summable
  · simpa only [hr,ite_false,add_zero] using h12

/-- Anisotropic zero-frequency decay with the exact complementary-modulus support. -/
theorem tsum_majorant_le (q r : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑' m, majorant q r a b c m) ≤ bound q r a b c := by
  have h1 := (summable_nonzeroWeight q hq ha).hasSum
  have h2 := (summable_gcd_decay q hq hb).hasSum
  have h3 := (summable_gcd_decay q hq hc).hasSum
  have hz : HasSum (atom q) (q:ℝ) := hasSum_ite_eq (0:ℤ) (q:ℝ)
  have h12 := (hasSum_product h1 hz h3).add (hasSum_product h1 h2 hz)
  have ht : (∑' m, majorant q r a b c m) =
      (∑' m, nonzeroWeight q a m)*((q:ℝ)*(∑' m, signedWeight q c m)) +
      (∑' m, nonzeroWeight q a m)*((∑' m, signedWeight q b m)*(q:ℝ)) +
      if r=1 then q*((∑' m, signedWeight q b m)*(∑' m, signedWeight q c m)) else 0 := by
    by_cases hr : r=1
    · simpa only [majorant,hr,ite_true] using (h12.add (hasSum_product hz h2 h3)).tsum_eq
    · simpa only [majorant,hr,ite_false,add_zero] using h12.tsum_eq
  rw [ht]
  have h10 : 0 ≤ ∑' m, nonzeroWeight q a m := tsum_nonneg (nonzeroWeight_nonneg q a)
  have h20 : 0 ≤ ∑' m, signedWeight q b m := tsum_nonneg (signedWeight_nonneg q b)
  have h30 : 0 ≤ ∑' m, signedWeight q c m := tsum_nonneg (signedWeight_nonneg q c)
  have hn1 := nonzeroMass_nonneg q ha
  have hn2 := mass_nonneg q hb
  have hn3 := mass_nonneg q hc
  have h1b := tsum_nonzeroWeight_le q hq ha
  have h2b := tsum_gcd_decay_le q hq hb
  have h3b := tsum_gcd_decay_le q hq hc
  change (∑' m, signedWeight q b m) ≤ mass q b at h2b
  change (∑' m, signedWeight q c m) ≤ mass q c at h3b
  calc
    _ ≤ nonzeroMass q a*((q:ℝ)*mass q c)+nonzeroMass q a*(mass q b*(q:ℝ))+
      (if r=1 then q*(mass q b*mass q c) else 0) := by
      apply add_le_add
      · apply add_le_add <;> gcongr
      · split_ifs <;> gcongr
    _ = _ := by unfold bound; split_ifs <;> ring

theorem summable_supportedWeight (q r : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Summable (supportedWeight q r a b c) :=
  Summable.of_nonneg_of_le (supportedWeight_nonneg q r a b c)
    (supportedWeight_le_majorant q r a b c) (summable_majorant q r hq ha hb hc)

theorem tsum_supportedWeight_le (q r : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑' m, supportedWeight q r a b c m) ≤ bound q r a b c :=
  (Summable.tsum_le_tsum (supportedWeight_le_majorant q r a b c)
    (summable_supportedWeight q r hq ha hb hc) (summable_majorant q r hq ha hb hc)).trans
      (tsum_majorant_le q r hq ha hb hc)

theorem summable_and_tsum_le {q r : ℕ} (hq : q ≠ 0) {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 ≤ K)
    (f : Frequency → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hf : ∀ m, f m ≤ K*supportedWeight q r a b c m) :
    Summable f ∧ (∑' m, f m) ≤ K*bound q r a b c := by
  have hw := (summable_supportedWeight q r hq ha hb hc).mul_left K
  have hs := Summable.of_nonneg_of_le hf0 hf hw
  refine ⟨hs,(Summable.tsum_le_tsum hf hs hw).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_supportedWeight_le q r hq ha hb hc) hK

end DirichletWeylBound.SupportedZeroFrequencyDecay
