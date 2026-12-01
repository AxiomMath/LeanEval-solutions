module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfF9
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# `F₉` inside a field with nine elements (T3-F)

`Emb k`: a bijective ring homomorphism `phi : F9 →+* k`.  Built from `α` with `α² = α + 1`
(`ι = α + 1` has `ι² = -1`, `phi (2 + ι) = α`).
-/

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

open F9

variable {k : Type} [Field k]

theorem charP_three_of_card [Finite k] (hk : Nat.card k = 9) : CharP k 3 := by
  haveI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI := hp
  obtain ⟨n, hpp, hn⟩ := FiniteField.card k p
  rw [Nat.card_eq_fintype_card] at hk
  have h9 : p ∣ 3 ^ 2 := by
    have : p ∣ 9 := by rw [← hk, hn]; exact dvd_pow_self p n.pos.ne'
    simpa using this
  have hp3 : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 (hpp.dvd_of_dvd_pow h9)
  rw [hp3] at hp
  exact hp

/-- a bijective ring map from `F9` onto `k` -/
structure Emb (k : Type) [Field k] where
  phi : F9 →+* k
  surj : Function.Surjective phi
  inj : Function.Injective phi

/-- the map `a + b ι ↦ a + b ι₀` -/
@[expose] def phiHom [CharP k 3] (ι₀ : k) (h : ι₀ * ι₀ = -1) : F9 →+* k where
  toFun x := (ZMod.castHom (dvd_refl 3) k x.a) + (ZMod.castHom (dvd_refl 3) k x.b) * ι₀
  map_one' := by
    show (ZMod.castHom (dvd_refl 3) k 1) + (ZMod.castHom (dvd_refl 3) k 0) * ι₀ = 1
    simp
  map_zero' := by
    show (ZMod.castHom (dvd_refl 3) k 0) + (ZMod.castHom (dvd_refl 3) k 0) * ι₀ = 0
    simp
  map_add' x y := by
    show (ZMod.castHom (dvd_refl 3) k (x.a + y.a)) +
      (ZMod.castHom (dvd_refl 3) k (x.b + y.b)) * ι₀ = _
    simp only [map_add]; ring
  map_mul' x y := by
    show (ZMod.castHom (dvd_refl 3) k (x.a * y.a - x.b * y.b)) +
      (ZMod.castHom (dvd_refl 3) k (x.a * y.b + x.b * y.a)) * ι₀ = _
    simp only [map_add, map_sub, map_mul]
    linear_combination (-(ZMod.castHom (dvd_refl 3) k x.b) * (ZMod.castHom (dvd_refl 3) k y.b)) * h

theorem phiHom_apply [CharP k 3] (ι₀ : k) (h : ι₀ * ι₀ = -1) (x : F9) :
    phiHom ι₀ h x = (ZMod.castHom (dvd_refl 3) k x.a) + (ZMod.castHom (dvd_refl 3) k x.b) * ι₀ :=
  rfl

theorem exists_emb_of_alpha [Finite k] (hk : Nat.card k = 9) {α : k} (hα : α ^ 2 = α + 1) :
    ∃ E : Emb k, E.phi ⟨2, 1⟩ = α := by
  haveI := charP_three_of_card hk
  haveI : Fintype k := Fintype.ofFinite k
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hι : (α + 1) * (α + 1) = -1 := by linear_combination hα + (α + 1) * h3
  set cast3 := ZMod.castHom (dvd_refl 3) k with hcast
  have hinj3 : Function.Injective cast3 := (cast3).injective
  have hinj : Function.Injective (phiHom (α + 1) hι) := by
    intro x y hxy
    rw [phiHom_apply, phiHom_apply] at hxy
    by_cases hb : x.b = y.b
    · have ha : cast3 x.a = cast3 y.a := by rw [hb] at hxy; exact add_right_cancel hxy
      exact F9.ext (hinj3 ha) hb
    · exfalso
      have hdb : cast3 (x.b - y.b) ≠ 0 := fun h => hb (sub_eq_zero.1 ((map_eq_zero_iff _ hinj3).1 h))
      have hrel : cast3 (x.b - y.b) * (α + 1) = - cast3 (x.a - y.a) := by
        simp only [map_sub]; linear_combination hxy
      have hn : α + 1 = cast3 (-(x.a - y.a) / (x.b - y.b)) := by
        rw [map_div₀, map_neg]
        field_simp
        linear_combination hrel
      have hsq : cast3 ((-(x.a - y.a) / (x.b - y.b)) * (-(x.a - y.a) / (x.b - y.b))) = cast3 (-1) := by
        rw [map_mul, ← hn, hι, map_neg, map_one]
      have := hinj3 hsq
      revert this
      generalize (-(x.a - y.a) / (x.b - y.b)) = n
      revert n; decide
  have hcard : Fintype.card F9 = Fintype.card k := by
    rw [← Nat.card_eq_fintype_card (α := k), hk]; rfl
  have hbij := (Fintype.bijective_iff_injective_and_card (phiHom (α + 1) hι)).2 ⟨hinj, hcard⟩
  refine ⟨⟨phiHom (α + 1) hι, hbij.2, hinj⟩, ?_⟩
  rw [phiHom_apply]
  show cast3 2 + cast3 1 * (α + 1) = α
  rw [map_one]
  have : cast3 2 = 2 := by
    rw [show (2 : ZMod 3) = 1 + 1 from rfl, map_add, map_one]; norm_num
  rw [this]; linear_combination h3

end CFSG.LeanEval.Ore.ThreeFpf
