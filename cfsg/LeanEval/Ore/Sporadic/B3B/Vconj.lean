module

public import LeanEval.Ore.Sporadic.B3B.Cls

/-!
# B3B model: elements of `Mod` of order prime to 3 are `V`-conjugate to `(0, A)`; the projection `Mod →* S`
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

/-- the projection `(u, A) ↦ A` -/
@[expose] def Mod.toS : Mod →* S where
  toFun X := X.A
  map_one' := rfl
  map_mul' _ _ := rfl

/-- the affine action of `Mod` on `V` -/
@[expose] def smulV (X : Mod) (w : V) : V := X.u + act X.A w

theorem smulV_mul (X Y : Mod) (w : V) : smulV (X * Y) w = smulV X (smulV Y w) := by
  simp only [smulV, Mod.mul_def, act_add, act_mul, add_assoc]

theorem smulV_zero (X : Mod) : smulV X 0 = X.u := by simp [smulV, act_zero]

theorem smulV_pow_succ (X : Mod) (i : ℕ) : smulV (X ^ (i + 1)) 0 = smulV X (smulV (X ^ i) 0) := by
  rw [pow_succ', smulV_mul]

theorem act_sum (A : S) (n : ℕ) (f : ℕ → V) :
    act A (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, act A (f i) := by
  unfold act
  exact Matrix.mulVec_sum _ _ _

theorem act_smul (A : S) (c : ZMod 3) (w : V) : act A (c • w) = c • act A w := by
  unfold act
  exact Matrix.mulVec_smul _ _ _

/-- the orbit points `x_i = X^i • 0` -/
@[expose] def orbPt (X : Mod) (i : ℕ) : V := smulV (X ^ i) 0

theorem orbPt_succ (X : Mod) (i : ℕ) : orbPt X (i + 1) = smulV X (orbPt X i) := smulV_pow_succ X i

theorem orbPt_zero (X : Mod) : orbPt X 0 = 0 := by simp [orbPt, smulV, Mod.one_def, act_zero]

theorem orbPt_order (X : Mod) : orbPt X (orderOf X) = 0 := by
  haveI : Finite Mod := inferInstance
  simp [orbPt, pow_orderOf_eq_one, smulV, Mod.one_def, act_zero]

theorem orb_sum_shift (X : Mod) (n : ℕ) (hn : orbPt X n = 0) :
    ∑ i ∈ Finset.range n, orbPt X (i + 1) = ∑ i ∈ Finset.range n, orbPt X i := by
  have h1 := Finset.sum_range_succ (orbPt X) n
  have h2 := Finset.sum_range_succ' (orbPt X) n
  rw [hn, orbPt_zero] at *
  simp only [add_zero] at h1 h2
  rw [← h2, h1]

theorem orb_sum_eq (X : Mod) (n : ℕ) (hn : orbPt X n = 0) :
    (n : ZMod 3) • X.u + act X.A (∑ i ∈ Finset.range n, orbPt X i) = ∑ i ∈ Finset.range n, orbPt X i := by
  have h1 : ∑ i ∈ Finset.range n, smulV X (orbPt X i) =
      (n : ZMod 3) • X.u + act X.A (∑ i ∈ Finset.range n, orbPt X i) := by
    simp only [smulV, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, act_sum]
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
  have h2 : ∑ i ∈ Finset.range n, smulV X (orbPt X i) = ∑ i ∈ Finset.range n, orbPt X i := by
    rw [← orb_sum_shift X n hn]
    exact Finset.sum_congr rfl fun i _ => (orbPt_succ X i).symm
  exact h1.symm.trans h2

theorem zmod3_sq : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by decide

/-- a fixed point of the affine map `smulV X` when the order of `X` is prime to 3 -/
theorem exists_fixed (X : Mod) (hX : Nat.Coprime (orderOf X) 3) : ∃ p : V, smulV X p = p := by
  have hsum := orb_sum_eq X (orderOf X) (orbPt_order X)
  have hn3 : ((orderOf X : ℕ) : ZMod 3) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hX.symm h
  generalize ∑ i ∈ Finset.range (orderOf X), orbPt X i = s at hsum
  generalize ((orderOf X : ℕ) : ZMod 3) = c at hsum hn3
  refine ⟨c • s, ?_⟩
  unfold smulV
  rw [act_smul]
  have e : act X.A s = s - c • X.u := eq_sub_of_add_eq' hsum
  have hc : c * c = 1 := zmod3_sq c hn3
  rw [e, smul_sub, smul_smul, hc, one_smul]
  abel

/-- conjugating by a translation: `⟨v,1⟩ ⟨u,A⟩ ⟨v,1⟩⁻¹ = ⟨v + u - A v, A⟩` -/
theorem trans_conj (v u : V) (A : S) :
    (⟨v, 1⟩ : Mod) * ⟨u, A⟩ * (⟨v, 1⟩ : Mod)⁻¹ = ⟨v + u - act A v, A⟩ := by
  simp only [Mod.mul_def, Mod.inv_def, act_one, inv_one, one_mul, mul_one, act_neg, act_add]
  congr 1
  abel

theorem V_conj (X : Mod) (hX : Nat.Coprime (orderOf X) 3) :
    ∃ m : Mod, m * X * m⁻¹ = ⟨0, X.A⟩ := by
  obtain ⟨p, hp⟩ := exists_fixed X hX
  refine ⟨⟨-p, 1⟩, ?_⟩
  obtain ⟨u, A⟩ := X
  rw [trans_conj]
  simp only [smulV] at hp
  have h0 : -p + u - act A (-p) = 0 := by
    rw [act_neg]
    generalize act A p = q at hp
    subst hp
    abel
  rw [h0]

end CFSG.LeanEval.Ore.B3B.H3a
