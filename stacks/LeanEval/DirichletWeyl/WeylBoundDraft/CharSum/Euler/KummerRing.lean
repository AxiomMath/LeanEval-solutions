module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Local rigidity of `m`-th roots of unity

If `x^m = y^m` in a ring `R`, `x` is a unit, `m` is invertible and `ξ ∈ k` is a primitive `m`-th
root of unity in a field `k` mapping to `R`, then around every prime `p` of `R` we have
`y = ξ^n x` (on a basic open neighbourhood of `p`) for some `n`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum.Kummer.Cover

open IsLocalRing
open scoped IsLocalRing

/-- Around each prime, `y = ξ^n x` locally, when `x^m = y^m`. -/
theorem exists_mul_eq_of_pow_eq {k R : Type*} [Field k] [CommRing R] (ψ : k →+* R) {ξ : k}
    {m : ℕ} [NeZero m] (hξ : IsPrimitiveRoot ξ m) (hm : IsUnit (m : R)) {x y : R}
    (hx : IsUnit x) (hxy : x ^ m = y ^ m) (p : Ideal R) [p.IsPrime] :
    ∃ n : ℕ, ∃ s ∈ p.primeCompl, s * (ψ ξ ^ n * x - y) = 0 := by
  let S := Localization.AtPrime p
  let f : R →+* S := algebraMap R S
  let g : R →+* ResidueField S := (residue S).comp f
  have hψ : (g.comp ψ).comp (RingHom.id k) = g.comp ψ := rfl
  have hinj : Function.Injective (g.comp ψ) := (g.comp ψ).injective
  have hprim : IsPrimitiveRoot (g (ψ ξ)) m := hξ.map_of_injective (f := g.comp ψ) hinj
  have hgx : IsUnit (g x) := hx.map g
  have hgy : (g y) ^ m = (g x) ^ m := by rw [← map_pow, ← map_pow, hxy]
  have hx0 : g x ≠ 0 := hgx.ne_zero
  have hum : (g y / g x) ^ m = 1 := by
    rw [div_pow, hgy, div_self (pow_ne_zero _ hx0)]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hum
  refine ⟨i, ?_⟩
  -- the element `z = ξ^i x` and `w = y` in `S`
  set z : S := f (ψ ξ ^ i * x) with hz
  set w : S := f y with hw
  have hres : residue S w = residue S z := by
    have : g y = g (ψ ξ) ^ i * g x := by
      rw [hi, div_mul_cancel₀ _ hx0]
    simp only [hz, hw, map_mul, map_pow]
    exact this
  have hzm : z ^ m = w ^ m := by
    have hξR : ψ ξ ^ m = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
    have h3 : (ψ ξ ^ i * x) ^ m = y ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul, hξR, one_pow, one_mul, hxy]
    rw [hz, hw]
    simpa only [map_pow, map_mul] using congrArg f h3
  have hzu : IsUnit z := by
    have : IsUnit (ψ ξ) := hξ.isUnit (NeZero.ne m) |>.map ψ
    exact ((this.pow i).mul hx).map f
  have hmS : IsUnit (m : S) := by simpa using hm.map f
  have hsum : IsUnit (∑ j ∈ Finset.range m, w ^ j * z ^ (m - 1 - j)) := by
    rw [← residue_ne_zero_iff_isUnit, map_sum]
    have : ∀ j ∈ Finset.range m, residue S (w ^ j * z ^ (m - 1 - j)) = residue S z ^ (m - 1) := by
      intro j hj
      rw [map_mul, map_pow, map_pow, hres, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hj
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · have := (residue_ne_zero_iff_isUnit (x := (m : S))).2 hmS
      simpa using this
    · exact (residue_ne_zero_iff_isUnit _).2 hzu
  have hdiff : w - z = 0 := by
    have h1 := geom_sum₂_mul w z m
    rw [hzm, sub_self] at h1
    exact hsum.mul_right_eq_zero.1 h1
  have h0 : f (ψ ξ ^ i * x - y) = 0 := by
    rw [map_sub]
    rw [sub_eq_zero] at hdiff ⊢
    exact hdiff.symm
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl S _).1 h0
  exact ⟨s, s.2, hs⟩

end DirichletWeylBound.CharSum.Kummer.Cover
