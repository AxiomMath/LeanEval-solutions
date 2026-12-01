module

public import LeanEval.Ore.Sporadic.B3B.HeisMap
public import LeanEval.Ore.Sporadic.B3B.HeisAut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# `Heis → G` is a homomorphism, injective when `z ≠ 1` and the form is nondegenerate
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped commutatorElement

variable {G : Type*} [Group G]

namespace HPres

variable (H : HPres G) (n : ℕ)

theorem ext_zero : ext n (0 : Fin n → F3) = 0 := by
  funext i; unfold ext; by_cases h : i < n <;> simp [h]

theorem P_zero_vec : H.P n (0 : ℕ → F3) = 1 := by
  unfold P
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  simp [rp_zero]

theorem qv_zero : qv H n (0 : Fin n → F3) = 0 := by
  unfold qv S
  simp [ext_zero]

/-- the map `Heis → G` -/
@[expose] def phi (x : Heis (altForm H n)) : G := H.P n (ext n x.v) * H.zp (x.a + qv H n x.v)

theorem phi_mul (x y : Heis (altForm H n)) : phi H n (x * y) = phi H n x * phi H n y := by
  have hc : ∀ (a : F3) (g : G), H.zp a * g = g * H.zp a := fun a g => (H.zp_central a g).symm
  have hcoc := cocycle H n x.v y.v
  have hP := H.P_mul (ext n x.v) (ext n y.v) n
  have e1 : x.a + y.a + 2 * Bv H n x.v y.v + qv H n (x.v + y.v) =
      H.E n (ext n x.v) (ext n y.v) + (x.a + qv H n x.v) + (y.a + qv H n y.v) := by
    linear_combination (-1 : F3) * hcoc
  have hB : (altForm H n).B x.v y.v = Bv H n x.v y.v := rfl
  show H.P n (ext n (x.v + y.v)) * H.zp (x.a + y.a + 2 * (altForm H n).B x.v y.v +
      qv H n (x.v + y.v)) = (H.P n (ext n x.v) * H.zp (x.a + qv H n x.v)) *
      (H.P n (ext n y.v) * H.zp (y.a + qv H n y.v))
  rw [hB, e1, ext_add, H.zp_add, H.zp_add]
  calc H.P n (ext n x.v + ext n y.v) * (H.zp (H.E n (ext n x.v) (ext n y.v)) * H.zp (x.a + qv H n x.v) *
        H.zp (y.a + qv H n y.v))
      = (H.P n (ext n x.v + ext n y.v) * H.zp (H.E n (ext n x.v) (ext n y.v))) *
          H.zp (x.a + qv H n x.v) * H.zp (y.a + qv H n y.v) := by simp only [mul_assoc]
    _ = (H.P n (ext n x.v) * H.P n (ext n y.v)) * H.zp (x.a + qv H n x.v) *
          H.zp (y.a + qv H n y.v) := by rw [← hP]
    _ = H.P n (ext n x.v) * (H.zp (x.a + qv H n x.v) * H.P n (ext n y.v)) *
          H.zp (y.a + qv H n y.v) := by rw [hc (x.a + qv H n x.v) (H.P n (ext n y.v))]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- the homomorphism `Heis → G` -/
@[expose] def heisHom : Heis (altForm H n) →* G := MonoidHom.mk' (phi H n) (phi_mul H n)

theorem heisHom_apply (x : Heis (altForm H n)) : heisHom H n x = phi H n x := rfl

theorem heisHom_cen (c : F3) : heisHom H n (Heis.cen c) = H.zp c := by
  show H.P n (ext n (0 : Fin n → F3)) * H.zp (c + qv H n 0) = H.zp c
  rw [ext_zero, P_zero_vec, qv_zero, one_mul, add_zero]

theorem zp_eq_one_iff (hz1 : H.z ≠ 1) (c : F3) : H.zp c = 1 ↔ c = 0 := by
  constructor
  · intro h
    unfold zp at h
    have hc : c.val < 3 := ZMod.val_lt c
    by_contra hne
    have hv : c.val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero c).1 h0)
    interval_cases hcv : c.val
    · exact absurd rfl hv
    · exact hz1 (by simpa using h)
    · apply hz1
      have h3 := H.z3
      have : H.z = H.z ^ 3 * (H.z ^ 2)⁻¹ := by group
      rw [this, h3, h]; simp
  · rintro rfl; exact H.zp_zero

theorem heisHom_injective (hz1 : H.z ≠ 1) (hnd : (altForm H n).B.Nondegenerate) :
    Function.Injective (heisHom H n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hx' : phi H n x = 1 := hx
  by_cases hv : x.v = 0
  · have hx0 : x = Heis.cen x.a := by ext <;> simp [Heis.cen, hv]
    rw [hx0, heisHom_cen] at hx
    have := (zp_eq_one_iff H hz1 x.a).1 hx
    rw [hx0, this]; ext <;> simp [Heis.cen, Heis.one_def]
  · exfalso
    obtain ⟨w, hw⟩ : ∃ w, (altForm H n).B x.v w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (hnd.1 x.v hcon)
    set y : Heis (altForm H n) := ⟨w, 0⟩
    have hcomm : x * y * x⁻¹ * y⁻¹ = Heis.cen ((altForm H n).B x.v w) := by
      rw [Heis.conj_apply]
      ext
      · simp [Heis.mul_def, Heis.inv_def, Heis.cen, y]
      · simp only [Heis.mul_def, Heis.inv_def, Heis.cen, y, map_neg, (altForm H n).B.map_zero]
        simp [(altForm H n).alt]
    have h1 : heisHom H n (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx]; simp
    rw [hcomm, heisHom_cen] at h1
    exact hw ((zp_eq_one_iff H hz1 _).1 h1)

theorem ext_single (i : Fin n) (k : ℕ) :
    ext n (Pi.single i (1 : F3)) k = if k = i.val then 1 else 0 := by
  unfold ext
  by_cases hk : k < n
  · simp only [hk, dite_true]
    by_cases hki : k = i.val
    · subst hki; simp
    · have : (⟨k, hk⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
      simp [Pi.single_apply, this, hki]
  · have : k ≠ i.val := fun h => hk (h ▸ i.2)
    simp [hk, this]

theorem P_single (i : Fin n) : ∀ m, i.val < m → m ≤ n →
    H.P m (ext n (Pi.single i (1 : F3))) = H.r i.val := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro him hmn
    rw [P_succ, ext_single]
    by_cases hmi : m = i.val
    · have h0 : H.P m (ext n (Pi.single i (1 : F3))) = 1 := by
        unfold P
        apply List.prod_eq_one
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        have hk' : k < m := List.mem_range.1 hk
        rw [ext_single, if_neg (by omega), rp_zero]
      rw [h0, if_pos hmi, one_mul, hmi]
      have h1 : (1 : F3).val = 1 := rfl
      simp [rp, h1]
    · have him' : i.val < m := by omega
      rw [if_neg hmi, rp_zero, mul_one]
      exact ih him' (by omega)

theorem qv_single (i : Fin n) : qv H n (Pi.single i (1 : F3)) = 0 := by
  unfold qv S
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b hb
  have hb' : b < a := Finset.mem_range.1 hb
  dsimp only
  rw [ext_single, ext_single]
  by_cases h : a = i.val <;> by_cases h' : b = i.val <;> simp [h, h'] <;> omega

/-- the standard generators map to the `r_i` -/
theorem heisHom_single (i : Fin n) :
    heisHom H n (⟨Pi.single i (1 : F3), 0⟩ : Heis (altForm H n)) = H.r i.val := by
  show H.P n (ext n (Pi.single i (1 : F3))) * H.zp (0 + qv H n (Pi.single i 1)) = H.r i.val
  rw [qv_single, add_zero, zp_zero, mul_one]
  exact P_single H n i n i.2 le_rfl

end HPres

end CFSG.LeanEval.Ore.B3B
