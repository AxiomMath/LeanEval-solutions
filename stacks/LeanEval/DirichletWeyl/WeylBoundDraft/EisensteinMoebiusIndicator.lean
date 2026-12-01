module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinResidueSums
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinMoebiusIndicator

open Complex ArithmeticFunction EisensteinResidueSums

/-- The sum over actual units is the complete sum with its genuine unit indicator. -/
theorem sum_units_eq_indicator (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    (∑ u : (ZMod M)ˣ, f u) = ∑ a : ZMod M, if IsUnit a then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (u : (ZMod M)ˣ) _ => (u : ZMod M))
  · intro u hu
    simp
  · intro u hu v hv huv
    exact Units.val_injective huv
  · intro a ha
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨u,Finset.mem_univ _,hu⟩
  · intro u hu
    rfl

/-- Exact Mobius inversion of the coprimality indicator. -/
theorem moebius_indicator (r a : ℕ) (hr : r ≠ 0) :
    (∑ k ∈ r.divisors, if k ∣ a then (moebius k : ℂ) else 0) =
      if a.Coprime r then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hg : Nat.gcd a r ≠ 0 := by
    intro h
    have := Nat.gcd_eq_zero_iff.mp h
    exact hr this.2
  have he : r.divisors.filter (fun k => k ∣ a) = (Nat.gcd a r).divisors := by
    ext k
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · intro h; exact ⟨⟨h.2,h.1.1⟩,hg⟩
    · intro h; exact ⟨⟨h.1.2,hr⟩,h.1.1⟩
  rw [he]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd a r))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply,Nat.Coprime] using h

/-- A Dirichlet character already annihilates all nonunits modulo its own level. -/
theorem character_unit_indicator {q r : ℕ} [NeZero q] [NeZero r]
    (θ : DirichletCharacter ℂ q) (a : ℕ) :
    (if IsUnit (a : ZMod (q*r)) then θ (a : ZMod q) else 0) =
      θ (a : ZMod q) * ∑ k ∈ r.divisors, if k ∣ a then (moebius k : ℂ) else 0 := by
  classical
  rw [moebius_indicator r a (NeZero.ne r)]
  simp only [ZMod.isUnit_iff_coprime]
  by_cases hq : a.Coprime q
  · by_cases hr : a.Coprime r
    · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hq,hr⟩),ite_eq_left hr,mul_one]
    · rw [ite_eq_right (fun h => hr (Nat.coprime_mul_iff_right.mp h).2),ite_eq_right hr,mul_zero]
  · have ht : θ (a : ZMod q) = 0 := θ.map_nonunit (by
      simpa only [ZMod.isUnit_iff_coprime] using hq)
    simp [ht]

end DirichletWeylBound.EisensteinMoebiusIndicator
