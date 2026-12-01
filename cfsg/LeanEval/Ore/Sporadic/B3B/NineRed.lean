module

public import LeanEval.Ore.Sporadic.B3B.NineKappa

/-!
# 9-layer: conjugation-closed predicate `GoodP` and the untwisting of a `3'`-element of `V ⋊ S`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- `X` (with 3-part `T`) is good: covered, `kappa T = 0`, or conjugate to (the inverse of) a witness -/
@[expose] def GoodP (W : Set Mod) (T X : Mod) : Prop :=
  Covered X ∨ kappa T = 0 ∨ (∃ m : Mod, m * X * m⁻¹ ∈ W) ∨ (∃ m : Mod, m * X⁻¹ * m⁻¹ ∈ W)

theorem GoodP.of_conj {W : Set Mod} {T X : Mod} (m : Mod) (hT : T ^ 3 = 1)
    (h : GoodP W (m * T * m⁻¹) (m * X * m⁻¹)) : GoodP W T X := by
  rcases h with ⟨n, hn⟩ | h | ⟨n, hn⟩ | ⟨n, hn⟩
  · left
    refine ⟨m⁻¹ * n, ?_⟩
    have := hn
    unfold Commute SemiconjBy at this ⊢
    have h2 : m⁻¹ * (m * X * m⁻¹ * (n * j0 * n⁻¹)) * m = m⁻¹ * (n * j0 * n⁻¹ * (m * X * m⁻¹)) * m := by
      rw [this]
    simpa [mul_assoc] using h2
  · right; left; rwa [kappa_conj T m hT] at h
  · right; right; left; exact ⟨n * m, by simpa [mul_assoc] using hn⟩
  · right; right; right; exact ⟨n * m, by simpa [mul_assoc] using hn⟩

theorem act_smul (A : S) (c : ZMod 3) (v : V) : act A (c • v) = c • act A v := by
  unfold act; exact Matrix.mulVec_smul _ _ _

/-- the additive map `act A` -/
@[expose] def actAdd (A : S) : V →+ V := ⟨⟨act A, act_zero A⟩, act_add A⟩

theorem actAdd_apply (A : S) (v : V) : actAdd A v = act A v := rfl

theorem act_sum (A : S) {ι : Type*} (s : Finset ι) (f : ι → V) :
    act A (∑ i ∈ s, f i) = ∑ i ∈ s, act A (f i) := by
  exact map_sum (actAdd A) f s

/-- a `3'`-element of `V ⋊ S` is conjugate by a translation to its linear part -/
theorem exists_untwist (k : ℕ) (hk3 : k.Coprime 3) (Y : Mod) (hY : Y ^ k = 1) :
    ∃ x : V, Mod.tr x * Y * (Mod.tr x)⁻¹ = ⟨0, Y.A⟩ := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk0 : (k : ZMod 3) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hk3.symm h
  have hcc : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by decide
  set B := Y.A with hB
  set w := Y.u with hw
  let v : ℕ → V := fun j => (Y ^ j).u
  have hv0 : v 0 = 0 := rfl
  have hvk : v k = 0 := by simp [v, hY, Mod.one_def]
  have hvs : ∀ j, v (j + 1) = w + act B (v j) := by
    intro j; simp only [v]; rw [pow_succ', Mod.mul_def]
  set S0 : V := ∑ j ∈ Finset.range k, v j with hS0
  have hBS : act B S0 = S0 - (k : ZMod 3) • w := by
    have h1 : act B S0 = ∑ j ∈ Finset.range k, (v (j + 1) - w) := by
      rw [hS0, act_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvs j]; abel
    have h2 : ∑ j ∈ Finset.range k, v (j + 1) = ∑ j ∈ Finset.range k, v j := by
      have a := Finset.sum_range_succ v k
      have b := Finset.sum_range_succ' v k
      rw [hvk, hv0] at *
      simp only [add_zero] at a b
      rw [← a, b]
    rw [h1, Finset.sum_sub_distrib, h2]
    rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  refine ⟨-((k : ZMod 3) • S0), ?_⟩
  rw [show Y = ⟨w, B⟩ from rfl, Mod.conj_tr]
  have hx : act B (-((k : ZMod 3) • S0)) = -((k : ZMod 3) • S0) + w := by
    rw [act_neg, act_smul, hBS, smul_sub, smul_smul, hcc _ hk0, one_smul]
    abel
  apply Mod.ext'
  · show w + -((k : ZMod 3) • S0) - act B (-((k : ZMod 3) • S0)) = 0
    rw [hx]; abel
  · rfl

end CFSG.LeanEval.Ore.B3B
