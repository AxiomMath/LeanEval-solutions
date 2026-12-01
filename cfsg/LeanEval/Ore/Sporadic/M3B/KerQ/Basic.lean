module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement

/-!
# P11 (generic part): elementary lemmas

* `triv_of_coprime`: an element `e` of order prime to 3, acting trivially on `Q/Z` and on `Z`
  (`Z` central of exponent 3), centralises `Q`.
* `inv_of_fpf`: a fixed-point-free involutory automorphism of a finite group inverts it, so the group
  is abelian.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

variable {H : Type*} [Group H]

theorem conj_pow_aux (e q d : H) (hd : e * d * e⁻¹ = d) (hdc : ∀ n : ℕ, d ^ n * q = q * d ^ n)
    (hq : e * q * e⁻¹ = d * q) : ∀ n : ℕ, e ^ n * q * (e ^ n)⁻¹ = d ^ n * q
  | 0 => by simp
  | n + 1 => by
    have h1 : e ^ (n + 1) * q * (e ^ (n + 1))⁻¹ = e * (e ^ n * q * (e ^ n)⁻¹) * e⁻¹ := by
      rw [pow_succ']; group
    rw [h1, conj_pow_aux e q d hd hdc hq n]
    calc e * (d ^ n * q) * e⁻¹ = (e * d ^ n * e⁻¹) * (e * q * e⁻¹) := by group
      _ = d ^ n * (d * q) := by
        rw [hq]
        congr 1
        have : e * d ^ n * e⁻¹ = (e * d * e⁻¹) ^ n := by rw [conj_pow]
        rw [this, hd]
      _ = d ^ (n + 1) * q := by rw [pow_succ']; group

/-- an element of order prime to 3 acting trivially on `Q/Z` and `Z` centralises `Q` -/
theorem triv_of_coprime (e : H) (Z : Subgroup H) (hZ3 : ∀ z ∈ Z, z ^ 3 = 1)
    (hZc : ∀ z ∈ Z, ∀ q : H, z * q = q * z) (hZfix : ∀ z ∈ Z, e * z * e⁻¹ = z)
    (he : Nat.Coprime (orderOf e) 3) (q : H) (hq : e * q * e⁻¹ * q⁻¹ ∈ Z) :
    e * q * e⁻¹ = q := by
  set d := e * q * e⁻¹ * q⁻¹ with hd
  have hdq : e * q * e⁻¹ = d * q := by rw [hd]; group
  have h := conj_pow_aux e q d (hZfix d hq) (fun n => hZc _ (Z.pow_mem hq n) q) hdq (orderOf e)
  rw [pow_orderOf_eq_one, inv_one, one_mul, mul_one] at h
  have h1 : d ^ orderOf e = 1 := by
    have : d ^ orderOf e * q = 1 * q := by rw [← h, one_mul]
    exact mul_right_cancel this
  have h3 : d ^ 3 = 1 := hZ3 d hq
  have : d = 1 := by
    have hg : Nat.gcd (orderOf e) 3 = 1 := he
    have := (pow_gcd_eq_one (a := d)).2 ⟨h1, h3⟩
    rwa [hg, pow_one] at this
  rw [hdq, this, one_mul]

end CFSG.LeanEval.Ore.M3B.KerQ

namespace CFSG.LeanEval.Ore.M3B.KerQ

/-- a finite group `E` with an involutory automorphism `φ` without non-trivial fixed points is
inverted by `φ`. -/
theorem inv_of_fpf {E : Type*} [Group E] [Finite E] (φ : E ≃* E) (hφ : ∀ x, φ (φ x) = x)
    (hfix : ∀ x, φ x = x → x = 1) (e : E) : φ e = e⁻¹ := by
  let f : E → E := fun x => x⁻¹ * φ x
  have hinj : Function.Injective f := by
    intro x y hxy
    have h : φ (y * x⁻¹) = y * x⁻¹ := by
      simp only [f] at hxy
      rw [map_mul, map_inv]
      have : y⁻¹ * φ y = x⁻¹ * φ x := hxy.symm
      calc φ y * (φ x)⁻¹ = y * (y⁻¹ * φ y) * (φ x)⁻¹ := by group
        _ = y * (x⁻¹ * φ x) * (φ x)⁻¹ := by rw [this]
        _ = y * x⁻¹ := by group
    have := hfix _ h
    exact (mul_inv_eq_one.1 this).symm
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) e
  rw [← hx]
  simp only [f, map_mul, map_inv, hφ]
  group

theorem comm_of_inv {E : Type*} [Group E] (φ : E ≃* E) (hinv : ∀ e, φ e = e⁻¹) (a b : E) :
    a * b = b * a := by
  have h1 := hinv (a * b)
  rw [map_mul, hinv, hinv, mul_inv_rev] at h1
  have := congrArg (fun x => x⁻¹) h1
  simp only [mul_inv_rev, inv_inv] at this
  exact this.symm

end CFSG.LeanEval.Ore.M3B.KerQ
