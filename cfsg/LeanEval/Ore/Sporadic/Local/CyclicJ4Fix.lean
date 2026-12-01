module

public import LeanEval.Ore.Sporadic.Local.CyclicJ4Wit
public import LeanEval.Ore.Sporadic.Local.Sylow
public import Mathlib.FieldTheory.Finiteness
public import CFSG.Sporadic.J4
public import CFSG.Sporadic.J4.Simple

/-!
# J4: fixed spaces on the 112-dimensional module exclude commuting big-prime pairs

`no_commute_of_fix`: if `u` and `w` commute, `w ^ p = 1` (`p` prime), `w` has no nonzero fixed
vector and `u` has a nonzero fixed space `W` with `2 ^ dim W < p`, then contradiction (the
`w`-orbit of a nonzero `v ∈ W` has `p` elements and lies in `W`).

With the kernel-checked dimensions of the witnesses (`dim Fix = 0, 2, 4, 0` for `p = 29, 31, 37,
43`) and Sylow (`p ∥ |J4|`), no element of order 29 commutes with one of order 31 or 37, and no
element of order 43 commutes with one of order 37.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.J4Fix

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier Matrix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem vecMul_pow_of_fix {M : Matrix (Fin 112) (Fin 112) (ZMod 2)} {v : Fin 112 → ZMod 2}
    (h : v ᵥ* M = v) : ∀ m : ℕ, v ᵥ* M ^ m = v
  | 0 => by rw [pow_zero, vecMul_one]
  | m + 1 => by rw [pow_succ, ← vecMul_vecMul, vecMul_pow_of_fix h m, h]

theorem fix_le_pow (g : J) (m : ℕ) : rowFix (φ g) ≤ rowFix (φ (g ^ m)) := by
  intro v hv
  rw [mem_rowFix] at hv ⊢
  rw [map_pow]
  exact vecMul_pow_of_fix hv m

theorem fix_pow_eq {g : J} {m : ℕ} (hm : Nat.Coprime m (orderOf g)) :
    rowFix (φ (g ^ m)) = rowFix (φ g) := by
  refine le_antisymm ?_ (fix_le_pow g m)
  obtain ⟨m', hm'⟩ := exists_pow_eq_self_of_coprime hm
  have := fix_le_pow (g ^ m) m'
  rwa [hm'] at this

theorem mem_fix_conj (x g : J) (v : Fin 112 → ZMod 2) :
    v ∈ rowFix (φ (x * g * x⁻¹)) ↔ v ᵥ* φ x ∈ rowFix (φ g) := by
  rw [mem_rowFix, mem_rowFix, map_mul, map_mul]
  have hx : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hx' : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro h
    calc v ᵥ* φ x ᵥ* φ g = v ᵥ* (φ x * φ g * φ x⁻¹) ᵥ* φ x := by
          rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc, hx,
            Matrix.mul_one]
      _ = v ᵥ* φ x := by rw [h]
  · intro h
    calc v ᵥ* (φ x * φ g * φ x⁻¹) = v ᵥ* φ x ᵥ* φ g ᵥ* φ x⁻¹ := by
          rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc]
      _ = v := by rw [h, vecMul_vecMul, hx', vecMul_one]

theorem finrank_fix_conj (x g : J) :
    Module.finrank (ZMod 2) (rowFix (φ (x * g * x⁻¹))) =
      Module.finrank (ZMod 2) (rowFix (φ g)) := by
  have hx : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hx' : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let e : (Fin 112 → ZMod 2) ≃ₗ[ZMod 2] (Fin 112 → ZMod 2) :=
    LinearEquiv.ofLinear (vecMulLinear (φ x⁻¹)) (vecMulLinear (φ x))
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hx'])
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hx])
  have hmap : (rowFix (φ g)).map (e : (Fin 112 → ZMod 2) →ₗ[ZMod 2] (Fin 112 → ZMod 2)) =
      rowFix (φ (x * g * x⁻¹)) := by
    ext v
    rw [mem_fix_conj, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change w ᵥ* φ x⁻¹ ᵥ* φ x ∈ _
      rwa [vecMul_vecMul, hx, vecMul_one]
    · intro hv
      refine ⟨v ᵥ* φ x, hv, ?_⟩
      change v ᵥ* φ x ᵥ* φ x⁻¹ = v
      rw [vecMul_vecMul, hx', vecMul_one]
  rw [← hmap, LinearEquiv.finrank_map_eq]

theorem fix_one : rowFix (φ (1 : J)) = ⊤ := by
  ext v
  simp [mem_rowFix]

theorem mem_fix_of_comm {A B : Matrix (Fin 112) (Fin 112) (ZMod 2)} (h : A * B = B * A)
    {v : Fin 112 → ZMod 2} (hv : v ∈ rowFix B) : v ᵥ* A ∈ rowFix B := by
  rw [mem_rowFix] at hv ⊢
  rw [vecMul_vecMul, h, ← vecMul_vecMul, hv]

theorem pow_mul_comm' {u w : J} (h : w * u = u * w) : ∀ i : ℕ, w ^ i * u = u * w ^ i
  | 0 => by rw [pow_zero, one_mul, mul_one]
  | i + 1 => by rw [pow_succ, mul_assoc, h, ← mul_assoc, pow_mul_comm' h i, mul_assoc]

theorem comm_phi_pow {u w : J} (hc : Commute u w) (i : ℕ) :
    φ (w ^ i) * φ u = φ u * φ (w ^ i) := by
  rw [← map_mul, ← map_mul, pow_mul_comm' hc.eq.symm i]

theorem no_commute_of_fix {u w : J} (hc : Commute u w) {p : ℕ} (hp : p.Prime) (hw : w ^ p = 1)
    (hFw : rowFix (φ w) = ⊥) (hFu : rowFix (φ u) ≠ ⊥)
    (hlt : 2 ^ Module.finrank (ZMod 2) (rowFix (φ u)) < p) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFu
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [fix_one] at hFw
    exact top_ne_bot hFw
  have how : orderOf w = p := orderOf_eq_prime hw hw1
  have hmem : ∀ i : ℕ, v ᵥ* φ (w ^ i) ∈ rowFix (φ u) := fun i =>
    mem_fix_of_comm (comm_phi_pow hc i) hv
  let f : Fin p → rowFix (φ u) := fun i => ⟨v ᵥ* φ (w ^ (i : ℕ)), hmem i⟩
  have hinj : Function.Injective f := by
    have key : ∀ i j : ℕ, i < j → j < p → v ᵥ* φ (w ^ i) = v ᵥ* φ (w ^ j) → False := by
      intro i j hij hjp he
      have h1 : v ᵥ* φ (w ^ (j - i)) = v := by
        have e1 : v ᵥ* φ (w ^ i) ᵥ* φ (w ^ (p - i)) = v := by
          rw [vecMul_vecMul, ← map_mul, ← pow_add, show i + (p - i) = p by omega, hw, map_one,
            vecMul_one]
        rw [he, vecMul_vecMul, ← map_mul, ← pow_add,
          show j + (p - i) = p + (j - i) by omega, pow_add, hw, one_mul] at e1
        exact e1
      have hcop : Nat.Coprime (j - i) (orderOf w) := by
        rw [how, Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
      have hvF : v ∈ rowFix (φ w) := by
        rw [← fix_pow_eq hcop, mem_rowFix]; exact h1
      rw [hFw, Submodule.mem_bot] at hvF
      exact hv0 hvF
    intro i j hij
    have he : v ᵥ* φ (w ^ (i : ℕ)) = v ᵥ* φ (w ^ (j : ℕ)) := by
      have := congrArg Subtype.val hij
      exact this
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd he (fun e => key i j h j.isLt e)
    · exact Fin.ext h
    · exact absurd he.symm (fun e => key j i h i.isLt e)
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod] at hcard
  omega

/-! ### All elements of order `p` -/

theorem finrank_fix_of_order {p : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ Nat.card J) {z u : J}
    (hz : orderOf z = p) (hu : orderOf u = p) :
    Module.finrank (ZMod 2) (rowFix (φ u)) = Module.finrank (ZMod 2) (rowFix (φ z)) := by
  have : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J CFSG.Sporadic.J4.j4Facts]; norm_num)
  have hdvd : p ∣ Nat.card J := hz ▸ orderOf_dvd_natCard z
  obtain ⟨x, k, hk0, hkp, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hdvd hnd hz hu
  rw [← finrank_fix_conj x u, hx, fix_pow_eq]
  rw [hz]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by
    have := Nat.le_of_dvd hk0 hd; omega) |>.symm

end CFSG.LeanEval.Ore.Cyclic.J4Fix
