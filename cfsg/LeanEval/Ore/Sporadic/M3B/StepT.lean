module

public import LeanEval.Ore.Sporadic.M3B.UPure
public import LeanEval.Ore.Sporadic.M3B.Orbit

/-!
# Step T: `2⁹ ∣ [C : H₀] - 1`

`two_pow_nine_dvd`: let `R ≤ H` be a subgroup of order `2¹⁴` with a faithful isometric action `ρ` on a
12-dimensional symplectic `𝔽₃`-space. Suppose every involution `r ∈ R` whose fixed space does not
have dimension 8 has a unique fixed point on `G ⧸ H`. Then `2⁹ ∣ [G : H] - 1`. The stabilisers in `R` of
the other points are u-pure, so they have order `≤ 32` (`upure_card_le`).

`conj_of_odd`: two involutions whose product has odd order are conjugate by a power of that
product. This is the lifting step: involutions of `H₀` with the same image mod the 3-group `Q` are
`Q`-conjugate.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open Module UPure

/-- Two involutions `x, y` with `yx` of odd order are conjugate by a power of `yx`. -/
theorem conj_of_odd {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hodd : Odd (orderOf (y * x))) : ∃ c ∈ Subgroup.zpowers (y * x), c⁻¹ * y * c = x := by
  set r := y * x with hr
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have h1 : r⁻¹ * y = y * r := by
    rw [hr, mul_inv_rev, hxi, hyi, mul_assoc, hy, mul_one, ← mul_assoc, hy, one_mul]
  have h2 : ∀ n : ℕ, (r ^ n)⁻¹ * y = y * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_inv_rev, mul_assoc, ih, ← mul_assoc, h1, mul_assoc, ← pow_succ', pow_succ]
  obtain ⟨k, hk⟩ := hodd
  refine ⟨r ^ (k + 1), Subgroup.npow_mem_zpowers r _, ?_⟩
  rw [h2, mul_assoc, ← pow_add, show k + 1 + (k + 1) = orderOf r + 1 by omega, pow_succ,
    pow_orderOf_eq_one, one_mul, hr, ← mul_assoc, hy, one_mul]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- **Step T.** -/
theorem two_pow_nine_dvd {G : Type*} [Group G] [Finite G] (H R : Subgroup G) (hR : R ≤ H)
    (hk : Nat.card R = 2 ^ 14) (ρ : R →* (Module.End K V)ˣ) (hρ : Function.Injective ρ)
    (hA : Alt B) (hN : NondegOn B ⊤) (hV : finrank K V = 12)
    (hpres : ∀ r, Pres B (ρ r : V →ₗ[K] V))
    (htype : ∀ r : R, orderOf r = 2 → finrank K (fixS (ρ r : V →ₗ[K] V)) ≠ 8 →
      FixUnique H (r : G)) :
    2 ^ 9 ∣ H.index - 1 := by
  have hp2 : IsPGroup 2 R := IsPGroup.of_card hk
  refine index_modEq_of_avoid H R Nat.prime_two hR hk (j := 5) (by norm_num)
    {x | ∃ r : R, (r : G) = x ∧ orderOf r = 2 ∧ finrank K (fixS (ρ r : V →ₗ[K] V)) ≠ 8} ?_ ?_
  · rintro _ ⟨r, rfl, h2, h8⟩
    exact htype r h2 h8
  · intro P hP hav
    have ud : UData B ((P.subgroupOf R).map ρ) :=
      { hA := hA
        hN := hN
        hV := hV
        pres := by
          rintro _ ⟨r, -, rfl⟩
          exact hpres r
        pure := by
          rintro _ ⟨r, hr, rfl⟩ h2
          rw [orderOf_injective ρ hρ] at h2
          by_contra h8
          exact hav r (Subgroup.mem_subgroupOf.mp hr) ⟨r, rfl, h2, h8⟩
        two := by
          rintro _ ⟨r, -, rfl⟩
          obtain ⟨k, hk⟩ := hp2 r
          exact ⟨k, by rw [← map_pow, hk, map_one]⟩ }
    have := upure_card_le ud
    rw [Subgroup.card_map_of_injective hρ,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP).toEquiv] at this
    simpa using this

end CFSG.LeanEval.Ore.M3B
