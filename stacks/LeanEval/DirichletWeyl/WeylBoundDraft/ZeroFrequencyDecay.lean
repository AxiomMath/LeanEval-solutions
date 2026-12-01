module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GcdDecaySum
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroFrequency
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroFrequencyDecay

open GcdDecaySum

abbrev Frequency := ℤ × ℤ × ℤ

def product (f g h : ℤ → ℝ) (m : Frequency) : ℝ := f m.1*(g m.2.1*h m.2.2)

def mass (q : ℕ) (a : ℝ) : ℝ := q+2*a⁻¹*q.divisors.card

def atom (q : ℕ) (m : ℤ) : ℝ := if m=0 then q else 0

def planeMajorant (q : ℕ) (a b c : ℝ) (m : Frequency) : ℝ :=
  product (atom q) (signedWeight q b) (signedWeight q c) m +
  product (signedWeight q a) (atom q) (signedWeight q c) m +
  product (signedWeight q a) (signedWeight q b) (atom q) m

def zeroWeight (q : ℕ) (a b c : ℝ) (m : Frequency) : ℝ :=
  if m.1*m.2.1*m.2.2=0 then product (signedWeight q a) (signedWeight q b) (signedWeight q c) m else 0

def planeBound (q : ℕ) (a b c : ℝ) : ℝ :=
  q*(mass q b*mass q c+mass q a*mass q c+mass q a*mass q b)

theorem mass_nonneg (q : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ mass q a := by
  unfold mass
  positivity

theorem hasSum_product {f g h : ℤ → ℝ} {F G H : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) (hh : HasSum h H) :
    HasSum (product f g h) (F*(G*H)) := by
  have hgh : Summable (fun m : ℤ×ℤ => g m.1*h m.2) :=
    summable_mul_of_summable_norm (f := g) (g := h) hg.summable.norm hh.summable.norm
  have hgh' : HasSum (fun m : ℤ×ℤ => g m.1*h m.2) (G*H) := HasSum.mul (f := g) (g := h) hg hh hgh
  have hs : Summable (fun m : Frequency => f m.1*(g m.2.1*h m.2.2)) :=
    summable_mul_of_summable_norm (f := f) (g := fun m : ℤ×ℤ => g m.1*h m.2) hf.summable.norm hgh.norm
  exact HasSum.mul (f := f) (g := fun m : ℤ×ℤ => g m.1*h m.2) hf hgh' hs

theorem zeroWeight_nonneg (q : ℕ) (a b c : ℝ) (m : Frequency) : 0 ≤ zeroWeight q a b c m := by
  unfold zeroWeight product
  split_ifs
  · exact mul_nonneg (signedWeight_nonneg _ _ _) (mul_nonneg (signedWeight_nonneg _ _ _) (signedWeight_nonneg _ _ _))
  · rfl

theorem zeroWeight_le_planeMajorant (q : ℕ) (a b c : ℝ) (m : Frequency) :
    zeroWeight q a b c m ≤ planeMajorant q a b c m := by
  obtain ⟨m1,m2,m3⟩ := m
  by_cases h1 : m1=0 <;> by_cases h2 : m2=0 <;> by_cases h3 : m3=0 <;>
    simp [zeroWeight,planeMajorant,product,atom,h1,h2,h3,mul_eq_zero,signedWeight,decay] <;> positivity

theorem hasSum_planeMajorant (q : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasSum (planeMajorant q a b c)
      (q*((∑' m, signedWeight q b m)*(∑' m, signedWeight q c m) +
          (∑' m, signedWeight q a m)*(∑' m, signedWeight q c m) +
          (∑' m, signedWeight q a m)*(∑' m, signedWeight q b m))) := by
  have h1 := (summable_gcd_decay q hq ha).hasSum
  have h2 := (summable_gcd_decay q hq hb).hasSum
  have h3 := (summable_gcd_decay q hq hc).hasSum
  have hz : HasSum (atom q) (q:ℝ) := hasSum_ite_eq (0:ℤ) (q:ℝ)
  convert ((hasSum_product hz h2 h3).add (hasSum_product h1 hz h3)).add (hasSum_product h1 h2 hz) using 1 <;> first | rfl | ring

theorem tsum_planeMajorant_le (q : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑' m, planeMajorant q a b c m) ≤ planeBound q a b c := by
  rw [(hasSum_planeMajorant q hq ha hb hc).tsum_eq]
  unfold planeBound
  have h1 := tsum_gcd_decay_le q hq ha
  have h2 := tsum_gcd_decay_le q hq hb
  have h3 := tsum_gcd_decay_le q hq hc
  have hn (x : ℝ) : 0 ≤ ∑' m, signedWeight q x m := tsum_nonneg (signedWeight_nonneg q x)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  exact add_le_add (add_le_add
    (mul_le_mul h2 h3 (hn c) (mass_nonneg q hb))
    (mul_le_mul h1 h3 (hn c) (mass_nonneg q ha)))
    (mul_le_mul h1 h2 (hn b) (mass_nonneg q ha))

/-- All signed zero-frequency patterns are controlled by three convergent coordinate planes. -/
theorem summable_zeroWeight (q : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Summable (zeroWeight q a b c) :=
  Summable.of_nonneg_of_le (zeroWeight_nonneg q a b c) (zeroWeight_le_planeMajorant q a b c)
    (hasSum_planeMajorant q hq ha hb hc).summable

theorem tsum_zeroWeight_le (q : ℕ) (hq : q ≠ 0) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑' m, zeroWeight q a b c m) ≤ planeBound q a b c :=
  (Summable.tsum_le_tsum (zeroWeight_le_planeMajorant q a b c)
    (summable_zeroWeight q hq ha hb hc) (hasSum_planeMajorant q hq ha hb hc).summable).trans
      (tsum_planeMajorant_le q hq ha hb hc)

/-- A reusable actual-series comparison; overlaps at axes and the origin remain harmless. -/
theorem summable_and_tsum_le {q : ℕ} (hq : q ≠ 0) {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 ≤ K)
    (f : Frequency → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hf : ∀ m, f m ≤ K*zeroWeight q a b c m) :
    Summable f ∧ (∑' m, f m) ≤ K*planeBound q a b c := by
  have hw := (summable_zeroWeight q hq ha hb hc).mul_left K
  have hs := Summable.of_nonneg_of_le hf0 hf hw
  refine ⟨hs, (Summable.tsum_le_tsum hf hs hw).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_zeroWeight_le q hq ha hb hc) hK

def decayProduct (a b c : ℝ) (m : Frequency) : ℝ :=
  decay a |(m.1:ℝ)| *(decay b |(m.2.1:ℝ)| *decay c |(m.2.2:ℝ)|)

theorem decayProduct_nonneg (a b c : ℝ) (m : Frequency) : 0 ≤ decayProduct a b c m :=
  mul_nonneg (decay_nonneg _ _) (mul_nonneg (decay_nonneg _ _) (decay_nonneg _ _))

/-- The signed complete arithmetic factor in the actual minus Poisson formula. -/
def arithmeticTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (m : Frequency) : ℂ :=
  χ (-1)*CompleteCharacterSum.completeSum χ (-(m.1 : ZMod (q*r))) m.2.1 m.2.2

def completeZero {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (a b c : ℝ) (m : Frequency) : ℝ :=
  if m.1*m.2.1*m.2.2=0 then ‖arithmeticTerm (r := r) χ m‖*decayProduct a b c m else 0

/-- An infinite, absolutely convergent zero-frequency arithmetic bound with exact scales. -/
theorem exists_completeSum_decay_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ a b c : ℝ,
      0 < a → 0 < b → 0 < c →
      Summable (completeZero (r := r) χ a b c) ∧
      (∑' m, completeZero (r := r) χ a b c m) ≤
        (C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*planeBound q a b c := by
  obtain ⟨C,hC,hG⟩ := ZeroFrequency.exists_completeSum_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ a b c ha hb hc
  apply summable_and_tsum_le (NeZero.ne q) ha hb hc (by positivity)
  · intro m
    unfold completeZero
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (decayProduct_nonneg _ _ _ _)
    · rfl
  · intro m
    unfold completeZero zeroWeight
    split_ifs with hm
    · have hneg : (-m.1)*m.2.1*m.2.2=0 := by
        rw [show (-m.1)*m.2.1*m.2.2= -(m.1*m.2.1*m.2.2) by ring,hm,neg_zero]
      have hg := hG q r hq χ hχ (-m.1) m.2.1 m.2.2 hneg
      have hunit : ‖χ (-1)‖ = 1 := by
        simpa only [Units.val_neg,Units.val_one] using DirichletCharacter.unit_norm_eq_one χ (-1 : (ZMod q)ˣ)
      unfold arithmeticTerm
      rw [norm_mul,hunit,one_mul]
      simp only [Int.cast_neg,Int.natAbs_neg] at hg
      apply (mul_le_mul_of_nonneg_right hg (decayProduct_nonneg _ _ _ _)).trans_eq
      unfold product signedWeight decayProduct
      ring
    · simp

end DirichletWeylBound.ZeroFrequencyDecay
