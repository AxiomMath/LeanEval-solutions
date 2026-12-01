module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.FieldDef
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-!
# `F₉ = 𝔽₃[ω]/(ω² = ω + 1)` as a computable ring, and its evaluation into any field with 9 elements

`F9 := QuadraticAlgebra (ZMod 3) 1 1` has decidable equality, so tables over it can be checked by
`decide +kernel`; `F9.ev` transports to any finite field `K` with a root `θ` of `X² = X + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

instance : Fintype F9 := Fintype.ofEquiv _ F9.equivPair.symm

theorem F9.card : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr F9.equivPair]; simp

variable {K : Type*} [Field K] [CharP K 3]

/-- evaluation `ω ↦ θ` -/
noncomputable def F9.ev (θ : K) (hθ : θ ^ 2 = θ + 1) : F9 →+* K :=
  letI : Algebra (ZMod 3) K := ZMod.algebra K 3
  (QuadraticAlgebra.lift (R := ZMod 3) (a := 1) (b := 1) (A := K)
    ⟨θ, by rw [← pow_two, hθ]; simp [add_comm]⟩ : F9 →ₐ[ZMod 3] K).toRingHom

theorem F9.ev_apply (θ : K) (hθ : θ ^ 2 = θ + 1) (z : F9) :
    F9.ev θ hθ z = (ZMod.cast z.re : K) + (ZMod.cast z.im : K) * θ := by
  letI : Algebra (ZMod 3) K := ZMod.algebra K 3
  have := QuadraticAlgebra.lift_apply_apply (R := ZMod 3) (a := 1) (b := 1) (A := K)
    ⟨θ, by rw [← pow_two, hθ]; simp [add_comm]⟩ z
  have h2 : F9.ev θ hθ z = QuadraticAlgebra.lift (R := ZMod 3) (a := 1) (b := 1) (A := K)
    ⟨θ, by rw [← pow_two, hθ]; simp [add_comm]⟩ z := rfl
  rw [h2, this]
  simp only [Algebra.smul_def, mul_one, smul_eq_mul]
  rfl

theorem F9.ev_injective (θ : K) (hθ : θ ^ 2 = θ + 1) : Function.Injective (F9.ev θ hθ) := by
  let ι : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hι : Function.Injective ι := ZMod.castHom_injective K
  have key : ∀ u : F9, F9.ev θ hθ u = 0 → u = 0 := by
    intro u hu
    rw [F9.ev_apply] at hu
    have hu' : ι u.re + ι u.im * θ = 0 := by simpa [ι] using hu
    by_cases hb : u.im = 0
    · rw [hb] at hu'
      simp only [map_zero, zero_mul, add_zero] at hu'
      have : u.re = 0 := hι (by rw [hu', map_zero])
      ext <;> simp [this, hb]
    · exfalso
      have hib : ι u.im ≠ 0 := fun h => hb (hι (by rw [h, map_zero]))
      have hθc : θ = ι (-u.re * u.im⁻¹) := by
        have : ι u.im * θ = - ι u.re := by linear_combination hu'
        have h2 : θ = (- ι u.re) / ι u.im := by
          field_simp
          linear_combination this
        rw [h2]
        simp [map_mul, map_neg, map_inv₀, div_eq_mul_inv]
      rw [hθc] at hθ
      have : (-u.re * u.im⁻¹) ^ 2 = (-u.re * u.im⁻¹) + 1 := hι (by simpa using hθ)
      revert this
      generalize (-u.re * u.im⁻¹) = c
      revert c; decide
  intro z w h
  have := key (z - w) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

theorem F9.ev_surjective [Fintype K] (hK : Fintype.card K = 9) (θ : K) (hθ : θ ^ 2 = θ + 1) :
    Function.Surjective (F9.ev θ hθ) := by
  have := (Fintype.bijective_iff_injective_and_card (F9.ev θ hθ)).2 ⟨F9.ev_injective θ hθ, by
    rw [F9.card, hK]⟩
  exact this.2

end CFSG.LeanEval.Ore.SUn.Small2.Q3
