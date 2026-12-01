module

public import LeanEval.Ore.Sporadic.M3B.UPure5
public import LeanEval.Ore.Sporadic.M3B.Cover3
public import Mathlib.GroupTheory.OrderOfElement

/-!
# u-pure 2-groups, part 6: group-level facts

`D` is a subgroup of `(Module.End K V)ˣ` of isometries of `B`, every involution of which is u-type,
and every element of which has 2-power order.

* `faithful`: an element of a subgroup `Y` centralising the involution `d` and trivial on `V₋(d)`
  is `1`.
* `rank_two`: an involution commuting with two distinct commuting involutions `d, e` lies in
  `{d, e, de}`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

local notation "GLV" => (Module.End K V)ˣ

/-- The standing hypotheses on `D`. -/
structure UData (B : LinearMap.BilinForm K V) (DD : Subgroup GLV) : Prop where
  hA : Alt B
  hN : NondegOn B ⊤
  hV : finrank K V = 12
  pres : ∀ x ∈ DD, Pres B (x : V →ₗ[K] V)
  pure : ∀ x ∈ DD, orderOf x = 2 → finrank K (fixS (x : V →ₗ[K] V)) = 8
  two : ∀ x ∈ DD, ∃ k : ℕ, x ^ (2 ^ k) = 1

theorem val_mul_self {x : GLV} (h : orderOf x = 2) : (x : V →ₗ[K] V) * x = 1 := by
  have : x * x = 1 := by rw [← sq, ← h, pow_orderOf_eq_one]
  rw [← Units.val_mul, this, Units.val_one]

theorem orderOf_eq_two {x : GLV} (h1 : x * x = 1) (h2 : x ≠ 1) : orderOf x = 2 :=
  orderOf_eq_prime (by rw [sq, h1]) h2

theorem val_commute {x y : GLV} (h : Commute x y) : Commute (x : V →ₗ[K] V) y := by
  show (x : V →ₗ[K] V) * y = y * x
  rw [← Units.val_mul, h.eq, Units.val_mul]

theorem mul_self_of_commute {x y : GLV} (hx : x * x = 1) (hy : y * y = 1) (h : Commute x y) :
    (x * y) * (x * y) = 1 := by
  calc (x * y) * (x * y) = x * (y * x) * y := by simp [mul_assoc]
    _ = x * (x * y) * y := by rw [h.eq]
    _ = 1 := by rw [← mul_assoc, hx, one_mul, hy]

theorem mul_self_of_orderOf {x : GLV} (h : orderOf x = 2) : x * x = 1 := by
  rw [← sq, ← h, pow_orderOf_eq_one]

namespace UData

variable {DD : Subgroup (Module.End K V)ˣ} (ud : UData B DD)
include ud

theorem kleinData {d e : GLV} (hd : d ∈ DD) (he : e ∈ DD) (hd2 : orderOf d = 2)
    (he2 : orderOf e = 2) (hde : Commute d e) (hne : d ≠ e) :
    KleinData B (d : V →ₗ[K] V) e := by
  have hde1 : d * e ≠ 1 := by
    intro h
    apply hne
    calc d = d * (e * e) := by rw [mul_self_of_orderOf he2, mul_one]
      _ = e := by rw [← mul_assoc, h, one_mul]
  have hde2 : orderOf (d * e) = 2 :=
    orderOf_eq_two (mul_self_of_commute (mul_self_of_orderOf hd2) (mul_self_of_orderOf he2) hde)
      hde1
  refine ⟨ud.hA, ud.hN, ud.hV, val_mul_self hd2, val_mul_self he2, val_commute hde,
    ud.pres d hd, ud.pres e he, ud.pure d hd hd2, ud.pure e he he2, ?_⟩
  have := ud.pure (d * e) (DD.mul_mem hd he) hde2
  rwa [Units.val_mul] at this

theorem finrank_negS {d : GLV} (hd : d ∈ DD) (hd2 : orderOf d = 2) :
    finrank K (negS (d : V →ₗ[K] V)) = 4 := by
  have h := finrank_fix_add_neg (val_mul_self hd2)
  rw [ud.pure d hd hd2, ud.hV] at h
  omega

theorem pow_two_pow_eq_two {y : GLV} (hy : y ∈ DD) (hy1 : y ≠ 1) :
    ∃ m : ℕ, orderOf (y ^ (2 ^ m)) = 2 := by
  obtain ⟨k, hk⟩ := ud.two y hy
  have hdvd : orderOf y ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hy1 (orderOf_eq_one_iff.mp (by simpa using hjo))
  refine ⟨j - 1, ?_⟩
  rw [orderOf_pow' y (pow_ne_zero _ two_ne_zero), hjo]
  have : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hg : (2 ^ (j - 1) * 2).gcd (2 ^ (j - 1)) = 2 ^ (j - 1) :=
    Nat.gcd_eq_right (dvd_mul_right _ _)
  rw [this, hg, Nat.mul_div_cancel_left _ (pow_pos two_pos _)]

/-- **Faithfulness on `V₋(d)`.** -/
theorem faithful {Y : Subgroup GLV} (hY : Y ≤ DD) {d : GLV} (hd : d ∈ Y) (hd2 : orderOf d = 2)
    (hc : ∀ y ∈ Y, Commute y d) {y : GLV} (hy : y ∈ Y)
    (htriv : ∀ v ∈ negS (d : V →ₗ[K] V), (y : V →ₗ[K] V) v = v) : y = 1 := by
  by_contra hy1
  obtain ⟨m, hm⟩ := ud.pow_two_pow_eq_two (hY hy) hy1
  set x := y ^ (2 ^ m) with hx
  have hxY : x ∈ Y := Y.pow_mem hy _
  have hxtriv : ∀ v ∈ negS (d : V →ₗ[K] V), (x : V →ₗ[K] V) v = v := by
    intro v hv
    rw [hx, Units.val_pow_eq_pow_val]
    induction (2 ^ m) with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, htriv v hv, ih]
  have h4 := ud.finrank_negS (hY hd) hd2
  by_cases hxd : x = d
  · -- `d` is trivial on `V₋(d)`, so `V₋(d) = 0`
    have : negS (d : V →ₗ[K] V) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h1 := hxtriv v hv
      rw [hxd, mem_negS.mp hv] at h1
      exact (Submodule.mem_bot K).mpr (eq_zero_of_add_self (by
        nth_rewrite 2 [← h1]; exact add_neg_cancel v))
    rw [this, finrank_bot] at h4
    omega
  · have kd := ud.kleinData (hY hxY) (hY hd) hm hd2 (hc x hxY) hxd
    obtain ⟨-, -, -, h2⟩ := kd.dims
    have : (negS (x : V →ₗ[K] V) ⊓ negS (d : V →ₗ[K] V) : Submodule K V) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h1 := hxtriv v hv.2
      rw [mem_negS.mp hv.1] at h1
      exact (Submodule.mem_bot K).mpr (eq_zero_of_add_self (by
        nth_rewrite 2 [← h1]; exact add_neg_cancel v))
    rw [this, finrank_bot] at h2
    omega

/-- **Rank lemma** at group level. -/
theorem rank_two {d e f : GLV} (hd : d ∈ DD) (he : e ∈ DD) (hf : f ∈ DD) (hd2 : orderOf d = 2)
    (he2 : orderOf e = 2) (hf2 : orderOf f = 2) (hde : Commute d e) (hne : d ≠ e)
    (hfd : Commute d f) (hfe : Commute e f) : f = d ∨ f = e ∨ f = d * e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have kd := ud.kleinData hd he hd2 he2 hde hne
  have hd1 := mul_self_of_orderOf hd2
  have he1 := mul_self_of_orderOf he2
  have hf1 := mul_self_of_orderOf hf2
  have ne1 : ∀ {a b : GLV}, b * b = 1 → a ≠ b → a * b ≠ 1 := by
    intro a b hb hab h
    apply hab
    calc a = a * (b * b) := by rw [hb, mul_one]
      _ = b := by rw [← mul_assoc, h, one_mul]
  have hfd2 : orderOf (f * d) = 2 :=
    orderOf_eq_two (mul_self_of_commute hf1 hd1 hfd.symm) (ne1 hd1 h1)
  have hfe2 : orderOf (f * e) = 2 :=
    orderOf_eq_two (mul_self_of_commute hf1 he1 hfe.symm) (ne1 he1 h2)
  have hde1 := mul_self_of_commute hd1 he1 hde
  have hfde2 : orderOf (f * (d * e)) = 2 :=
    orderOf_eq_two (mul_self_of_commute hf1 hde1 (hfd.mul_left hfe).symm) (ne1 hde1 h3)
  have g1 := ud.pure f hf hf2
  have g2 := ud.pure (f * d) (DD.mul_mem hf hd) hfd2
  have g3 := ud.pure (f * e) (DD.mul_mem hf he) hfe2
  have g4 := ud.pure (f * (d * e)) (DD.mul_mem hf (DD.mul_mem hd he)) hfde2
  simp only [Units.val_mul] at g2 g3 g4
  exact no_rank3 kd (val_mul_self hf2) (val_commute hfd) (val_commute hfe) (ud.pres f hf)
    g1 g2 g3 g4

end UData

end CFSG.LeanEval.Ore.M3B.UPure
