module

public import LeanEval.Ore.Lie.TwistedE6.G.FourInverters
public import LeanEval.Ore.Lie.TwistedE6.G.FourWire
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Final

/-!
# ²E₆(4), node 0: `four0_datum` from `four0_cover_fpf` and `four0_inverters`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore Matrix
  CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem char_two_of_card16 (hk : Nat.card k = 4 ^ 2) : (2 : k) = 0 := by
  haveI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI := hp
  obtain ⟨n, hpp, hn⟩ := FiniteField.card k p
  rw [Nat.card_eq_fintype_card] at hk
  have h4 : p ∣ 2 ^ 4 := by
    have : p ∣ 4 ^ 2 := by rw [← hk, hn]; exact dvd_pow_self p n.pos.ne'
    simpa using this
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h4)
  subst hp2
  exact CharP.cast_eq_zero k 2

/-- **Node-0 SU₆(4) datum.** -/
theorem four0_datum (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4)
    (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1)
    (z : fixedGroup k θ) (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν))
    (hzL : z ∈ LeviN k θ (nf 0) hθ) (hcent : ∀ b ∈ LeviN k θ (nf 0) hθ, z * b = b * z) :
    ∃ f : SU6 θ, (∀ A : SU6 θ, ∃ P Q : SU6 θ, A = P * f * P⁻¹ * (Q * f⁻¹ * Q⁻¹)) ∧
      ∀ j : ℤ, ∃ (α β : ℤ) (ω : fixedGroup k θ), α + β = j ∧
        (∀ y ∈ NegRadN k θ (nf 0) 1,
          (z ^ α * su6Hom θ f) * y = y * (z ^ α * su6Hom θ f) → y = 1) ∧
        (∀ y ∈ RadN k θ (nf 0) 1,
          (z ^ β * (su6Hom θ f)⁻¹) * y = y * (z ^ β * (su6Hom θ f)⁻¹) → y = 1) ∧
        ω * (z ^ α * su6Hom θ f)⁻¹ * ω⁻¹ = z ^ β * (su6Hom θ f)⁻¹ := by
  obtain ⟨f, hcov, hneg, hpos⟩ := four0_cover_fpf hθ hk hFr ν hν hν1 hν2 hν3 z hz hzL hcent
  refine ⟨f, hcov, four0_inverters ν hν3 z hz f ?_ hneg hpos⟩
  exact hcent _ (su6Hom_mem_levi hk hFr (char_two_of_card16 hk) hθ f)

end CFSG.LeanEval.Ore.TwistedE6Core
