module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXCount2

/-!
Existence of vectors with annihilator exactly the minimal polynomial.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_isExact_pow (T : Module.End K V) {m : K[X]} (hm0 : m ≠ 0) (hmT : aeval T m = 0)
    (hmin : ∀ g : K[X], aeval T g = 0 → m ∣ g) {p : K[X]} (hp : Prime p) (i : ℕ)
    (hdvd : p ^ i ∣ m) : ∃ x, IsExact T (p ^ i) x := by
  cases i with
  | zero => exact ⟨0, by simp [IsExact]⟩
  | succ j =>
    by_contra hno
    push Not at hno
    have hno' : ∀ x, aeval T (p ^ (j + 1)) x = 0 → aeval T (p ^ j) x = 0 := by
      intro x hx
      by_contra hne
      exact hno x ((isExact_pow_succ_iff T hp j x).2 ⟨hx, hne⟩)
    have stab : ∀ n, j ≤ n → ∀ x, aeval T (p ^ (n + 1)) x = 0 → aeval T (p ^ n) x = 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hno'
      | succ n _ ih =>
        intro x hx
        have : aeval T (p ^ (n + 1)) (aeval T p x) = 0 := by
          rw [← aeval_mul_apply, ← pow_succ]; exact hx
        have := ih _ this
        rw [← aeval_mul_apply, ← pow_succ] at this
        exact this
    obtain ⟨k, g, hnd, rfl⟩ := WfDvdMonoid.max_power_factor' hm0 hp.not_unit
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hm0
    have hkj : j + 1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : p ^ (k + 1) ∣ p ^ k * g := (pow_dvd_pow p (by omega)).trans hdvd
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h1
      exact hnd h1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hc : IsCoprime (p ^ (k' + 1)) g :=
      (hp.irreducible.coprime_iff_not_dvd.2 hnd).pow_left
    have hm' : aeval T (g * p ^ k') = 0 := by
      ext v
      have hv : v ∈ LinearMap.ker (aeval T (p ^ (k' + 1))) ⊔ LinearMap.ker (aeval T g) := by
        rw [Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc]
        simp [hmT]
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add,
        aeval_mul_eq_zero_right T g (stab k' (by omega) a ha),
        aeval_mul_eq_zero_left T (p ^ k') hb, add_zero]
      rfl
    have hm'0 : g * p ^ k' ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ hp.ne_zero)
    have hd := hmin _ hm'
    have e : p ^ (k' + 1) * g = p * (g * p ^ k') := by ring
    rw [e] at hd
    have : p * (g * p ^ k') ∣ 1 * (g * p ^ k') := by simpa using hd
    rw [mul_dvd_mul_iff_right hm'0] at this
    exact hp.not_unit (isUnit_of_dvd_one this)


theorem exists_isExact_of_dvd (T : Module.End K V) {m : K[X]} (hm0 : m ≠ 0)
    (hmT : aeval T m = 0) (hmin : ∀ g : K[X], aeval T g = 0 → m ∣ g) (f : K[X]) :
    f ∣ m → ∃ x, IsExact T f x := by
  refine UniqueFactorizationMonoid.induction_on_coprime f ?_ ?_ ?_ ?_
  · intro h; exact absurd (zero_dvd_iff.1 h) hm0
  · intro u hu _
    exact ⟨0, by rw [map_zero], fun g _ => hu.dvd⟩
  · intro p i hp hd
    exact exists_isExact_pow T hm0 hmT hmin hp i hd
  · intro x y hxy ihx ihy hd
    obtain ⟨x₁, hx₁⟩ := ihx (dvd_of_mul_right_dvd hd)
    obtain ⟨x₂, hx₂⟩ := ihy (dvd_of_mul_left_dvd hd)
    exact ⟨x₁ + x₂, (isExact_mul T ((isRelPrime_iff_isCoprime).1 hxy) hx₁.1 hx₂.1).2 ⟨hx₁, hx₂⟩⟩

end CFSG.LeanEval.Ore
