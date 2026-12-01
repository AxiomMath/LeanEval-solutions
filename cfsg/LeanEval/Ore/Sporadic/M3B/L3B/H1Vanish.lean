module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# `H¹` vanishing for a commuting pair `(a, d)` over `𝔽₃`

`a³ = 1` with `ker (a-1)² ≤ im (a-1)`, `d^m = 1` with `m` prime to `3`: every `b` killed by the
norm `1 + (ad) + … + (ad)^{3m-1}` is in `im (ad - 1)`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M

section H1Vanish

open Module LinearMap

local instance h1FactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- Geometric sum over `3k` terms for `a³ = 1`: `∑_{i<3k} aⁱ = k (1 + a + a²)`. -/
theorem geom_cube_sum {R : Type*} [Semiring R] (a : R) (ha3 : a ^ 3 = 1) (k : ℕ) :
    ∑ i ∈ Finset.range (3 * k), a ^ i = k • (1 + a + a ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : a ^ (3 * k) = 1 := by rw [pow_mul, ha3, one_pow]
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ a (3 * k + 1), pow_succ a (3 * k),
      e1, succ_nsmul, pow_two]
    simp only [one_mul]
    abel

/-- Cohomology vanishing for commuting `a` (unipotent of order `3`, free) and `d` of order dividing
`m` (prime to `3`): `ker (1 + (ad) + … + (ad)^{3m-1}) ≤ im (ad - 1)`. -/
theorem h1_vanish (a d : Module.End (ZMod 3) V) (hcomm : a * d = d * a) (ha3 : a ^ 3 = 1)
    (m : ℕ) (hm : (m : ZMod 3) ≠ 0) (hdm : d ^ m = 1)
    (hfree : ∀ x, ((a - 1) ^ 2 : Module.End (ZMod 3) V) x = 0 → x ∈ range (a - 1)) (b : V)
    (hb : (∑ i ∈ Finset.range (3 * m), (a * d) ^ i) b = 0) : b ∈ range (a * d - 1) := by
  have h3n : ∀ X : Module.End (ZMod 3) V, (3 : ℕ) • X = 0 := fun X => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
  have hac : Commute a d := hcomm
  set S : Module.End (ZMod 3) V := ∑ i ∈ Finset.range m, d ^ i with hS
  set c : ZMod 3 := (m : ZMod 3)⁻¹ with hc
  have hcm : c * (m : ZMod 3) = 1 := inv_mul_cancel₀ hm
  set e : Module.End (ZMod 3) V := c • S with he
  have hdS : d * S = S := by
    have h1 : d * S = ∑ i ∈ Finset.range m, d ^ (i + 1) := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (pow_succ' d i).symm
    have h2 := Finset.sum_range_succ (fun i => d ^ i) m
    have h3 := Finset.sum_range_succ' (fun i => d ^ i) m
    rw [h1]
    have : (∑ i ∈ Finset.range m, d ^ (i + 1)) + 1 = S + 1 := by
      simp only [pow_zero] at h3
      rw [← h3, h2, hdm]
    exact add_right_cancel this
  have hdSc : Commute d S := Commute.sum_right _ _ _ fun i _ => (Commute.refl d).pow_right i
  have hSd1 : S * d = S := by rw [← hdSc.eq]; exact hdS
  have hSd : ∀ i : ℕ, S * d ^ i = S := fun i => by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, hSd1]
  have hSS : S * S = (m : ZMod 3) • S := by
    have : S * S = ∑ i ∈ Finset.range m, S * d ^ i := by rw [← Finset.mul_sum]
    rw [this]
    simp only [hSd, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul]
  have hde : d * e = e := by rw [he, mul_smul_comm, hdS]
  have hdc : Commute d e := Commute.smul_right hdSc c
  have hed : e * d = e := by rw [← hdc.eq]; exact hde
  have hed' : ∀ i : ℕ, e * d ^ i = e := fun i => by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, hed]
  have hee : e * e = e := by
    rw [he, smul_mul_assoc, mul_smul_comm, smul_smul, hSS, smul_smul]
    rw [mul_assoc, hcm, mul_one]
  have hac' : Commute a e :=
    Commute.smul_right (Commute.sum_right _ _ _ fun i _ => hac.pow_right i) c
  have hP : (a - 1) ^ 2 = 1 + a + a ^ 2 := by
    have : (a - 1) ^ 2 = 1 + a + a ^ 2 - (3 : ℕ) • a := by noncomm_ring
    rw [this, h3n, sub_zero]
  have hcube : (a - 1) ^ 3 = 0 := by
    have : (a - 1) ^ 3 = a ^ 3 - 1 - (3 : ℕ) • a ^ 2 + (3 : ℕ) • a := by noncomm_ring
    rw [this, ha3, h3n, h3n]; simp
  have hca : Commute (a - 1) a := (Commute.refl a).sub_left (Commute.one_left a)
  have hcd : Commute (a - 1) d := hac.sub_left (Commute.one_left d)
  have hce : Commute (a - 1) e := hac'.sub_left (Commute.one_left e)
  -- part 1
  have heb : ((a - 1) ^ 2 : Module.End (ZMod 3) V) (e b) = 0 := by
    have h1 : e * (∑ i ∈ Finset.range (3 * m), (a * d) ^ i) =
        (∑ i ∈ Finset.range (3 * m), a ^ i) * e := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hac.mul_pow, ← mul_assoc, (hac'.symm.pow_right i).eq, mul_assoc, hed']
    have h2 : ((∑ i ∈ Finset.range (3 * m), a ^ i) * e) b = 0 := by
      rw [← h1, Module.End.mul_apply, hb, map_zero]
    rw [geom_cube_sum a ha3 m, ← Nat.cast_smul_eq_nsmul (ZMod 3), smul_mul_assoc,
      LinearMap.smul_apply, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 hm
    · rw [hP]; simpa [Module.End.mul_apply] using h2
  obtain ⟨v1, hv1⟩ := hfree _ heb
  have hade : (a * d - 1) * e = e * (a - 1) := by
    rw [sub_mul, mul_assoc, hde, one_mul, mul_sub, mul_one, hac'.eq]
  have hpart1 : (a * d - 1) (e v1) = e b := by
    have : (a * d - 1) (e v1) = ((a * d - 1) * e) v1 := rfl
    rw [this, hade, Module.End.mul_apply, hv1, ← Module.End.mul_apply, hee]
  -- part 2
  have hce2 : Commute e (a * d - 1) :=
    (hac'.symm.mul_right hdc.symm).sub_right (Commute.one_right e)
  set h : Module.End (ZMod 3) V := (a * d - 1) * (1 - e) + e with hh
  have heh : e * h = e := by
    have : e * ((a * d - 1) * (1 - e)) = 0 := by
      rw [← mul_assoc, hce2.eq, mul_assoc, mul_sub, mul_one, hee, sub_self, mul_zero]
    rw [hh, mul_add, this, zero_add, hee]
  have hinj : Function.Injective h := by
    refine (injective_iff_map_eq_zero h).2 fun w hw => ?_
    have hew : e w = 0 := by
      have : (e * h) w = e w := by rw [heh]
      rw [← this, Module.End.mul_apply, hw, map_zero]
    have hadw : (a * d) w = w := by
      have h1 : h w = (a * d - 1) w := by
        have : ((1 - e) : Module.End (ZMod 3) V) w = w := by
          rw [LinearMap.sub_apply, hew, sub_zero]; rfl
        rw [hh, LinearMap.add_apply, Module.End.mul_apply, this, hew, add_zero]
      rw [h1] at hw
      exact sub_eq_zero.1 (by simpa using hw)
    have step : ∀ j : ℕ, ((a - 1) ^ (j + 1) : Module.End (ZMod 3) V) w = 0 → ((a - 1) ^ j : Module.End (ZMod 3) V) w = 0 := by
      intro j hj
      set w' := ((a - 1) ^ j : Module.End (ZMod 3) V) w with hw'
      have hw1 : (a - 1) w' = 0 := by
        rw [hw', ← Module.End.mul_apply, ← pow_succ']; exact hj
      have haw' : a w' = w' := by
        have : (a - 1) w' = a w' - w' := by simp
        rw [this] at hw1; exact sub_eq_zero.1 hw1
      have hadw' : (a * d) w' = w' := by
        have hcm' : Commute ((a - 1) ^ j) (a * d) := (hca.mul_right hcd).pow_left j
        rw [hw', ← Module.End.mul_apply, ← hcm'.eq, Module.End.mul_apply, hadw]
      have hdw' : d w' = w' := by
        have : (a * d) w' = d w' := by
          rw [hcomm, Module.End.mul_apply, haw']
        rw [← this]; exact hadw'
      have hdpow : ∀ i : ℕ, (d ^ i) w' = w' := fun i => by
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ, Module.End.mul_apply, hdw', ih]
      have hew' : e w' = w' := by
        rw [he, LinearMap.smul_apply, hS, LinearMap.sum_apply]
        simp only [hdpow, Finset.sum_const, Finset.card_range]
        rw [Nat.cast_smul_eq_nsmul (ZMod 3) m w' |>.symm, smul_smul, hc, inv_mul_cancel₀ hm,
          one_smul]
      have hew'' : e w' = 0 := by
        rw [hw', ← Module.End.mul_apply, (hce.pow_left j).symm.eq, Module.End.mul_apply, hew, map_zero]
      rw [← hew', hew'']
    have h3 : ((a - 1) ^ 3 : Module.End (ZMod 3) V) w = 0 := by rw [hcube]; rfl
    have h2 := step 2 h3
    have h1 := step 1 h2
    have h0 := step 0 h1
    simpa using h0
  have hsurj : Function.Surjective h := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨y, hy⟩ := hsurj b
  have hey : e y = e b := by
    have : (e * h) y = e y := by rw [heh]
    rw [← this, Module.End.mul_apply, hy]
  refine ⟨(1 - e) y + e v1, ?_⟩
  rw [map_add, hpart1, ← hey]
  have : h y = (a * d - 1) ((1 - e) y) + e y := by
    rw [hh, LinearMap.add_apply, Module.End.mul_apply]
  rw [← this, hy]

open Matrix in
/-- Matrix (row vector) form of `h1_vanish` on `𝔽₃^n`. -/
theorem h1_vanish_mat {n : Type*} [Fintype n] [DecidableEq n]
    (A D : Matrix n n (ZMod 3)) (hAD : A * D = D * A) (hA3 : A ^ 3 = 1)
    (m : ℕ) (hm : (m : ZMod 3) ≠ 0) (hDm : D ^ m = 1)
    (hfree : ∀ u : n → ZMod 3, u ᵥ* (A - 1) ^ 2 = 0 → ∃ v : n → ZMod 3, v ᵥ* (A - 1) = u)
    (b : n → ZMod 3) (hb : b ᵥ* (∑ i ∈ Finset.range (3 * m), (A * D) ^ i) = 0) :
    ∃ v : n → ZMod 3, v ᵥ* (A * D - 1) = b := by
  set L := Matrix.toLinAlgEquiv' (R := ZMod 3) (n := n) with hL
  have hT : Aᵀ * Dᵀ = Dᵀ * Aᵀ := by
    rw [← transpose_mul, ← transpose_mul, hAD]
  have hLv : ∀ (M : Matrix n n (ZMod 3)) (v : n → ZMod 3), L Mᵀ v = v ᵥ* M := fun M v => by
    rw [hL, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_transpose]
  have key := h1_vanish (V := n → ZMod 3) (L Aᵀ) (L Dᵀ) (by rw [← map_mul, ← map_mul, hT])
    (by rw [← map_pow, ← transpose_pow, hA3, transpose_one, map_one]) m hm
    (by rw [← map_pow, ← transpose_pow, hDm, transpose_one, map_one])
    (fun x hx => by
      have h1 : ((L Aᵀ - 1) ^ 2 : Module.End (ZMod 3) (n → ZMod 3)) = L (((A - 1) ^ 2)ᵀ) := by
        rw [transpose_pow, transpose_sub, transpose_one, map_pow, map_sub, map_one]
      rw [h1, hLv] at hx
      obtain ⟨v, hv⟩ := hfree x hx
      refine ⟨v, ?_⟩
      have : (L Aᵀ - 1 : Module.End (ZMod 3) (n → ZMod 3)) = L ((A - 1)ᵀ) := by
        rw [transpose_sub, transpose_one, map_sub, map_one]
      rw [this, hLv, hv]) b
    (by
      have h1 : (∑ i ∈ Finset.range (3 * m), (L Aᵀ * L Dᵀ) ^ i : Module.End (ZMod 3) (n → ZMod 3)) =
          L ((∑ i ∈ Finset.range (3 * m), (A * D) ^ i)ᵀ) := by
        rw [transpose_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_mul, ← map_pow, transpose_pow, transpose_mul, hT]
      rw [h1, hLv]; exact hb)
  obtain ⟨v, hv⟩ := key
  refine ⟨v, ?_⟩
  have : (L Aᵀ * L Dᵀ - 1 : Module.End (ZMod 3) (n → ZMod 3)) = L ((A * D - 1)ᵀ) := by
    rw [transpose_sub, transpose_one, map_sub, map_one, transpose_mul, ← map_mul, hT]
  rw [this, hLv] at hv
  exact hv

end H1Vanish

end CFSG.LeanEval.Ore.M
