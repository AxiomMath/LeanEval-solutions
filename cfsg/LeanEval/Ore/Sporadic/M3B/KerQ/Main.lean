module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Arith

/-!
# P11 (generic part): `ker ρ = Q`

Abstract statement `ker_le_Q`; the instantiation to `H0`, `rhoH0` is `KerQ.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

variable {H Γ : Type*} [Group H] [Finite H] [Group Γ]

/-- `z` inverts the Hall subgroup, which is therefore abelian -/
theorem E_inverted (C : KerCtx H) (ρ : H →* Γ) (hK : C.K = ρ.ker) (E : Subgroup H) [E.Normal]
    (hEK : E ≤ C.K)
    (hE : ∀ c, c ∈ E ↔ c ∈ C.K ∧ (∀ q ∈ C.Q, c * q = q * c) ∧ Nat.Coprime (orderOf c) 3)
    (z : H) (hz2 : z * z = 1)
    (hlift : ∀ g ∈ ρ.range, ∃ c : H, c * z = z * c ∧ ρ c = g)
    (hP13 : Nat.card (Subgroup.centralizer ({z} : Set H)) ≤ 3 * Nat.card ρ.range)
    (hZnt : ∃ z0 ∈ C.Z, z0 ≠ 1) :
    (∀ e ∈ E, z * e * z⁻¹ = e⁻¹) ∧ (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) := by
  let φ : E ≃* E := MulAut.conjNormal z
  have hφ : ∀ x : E, ((φ x : E) : H) = z * x * z⁻¹ := fun x => rfl
  have hinv : ∀ x, φ (φ x) = x := by
    intro x
    apply Subtype.ext
    rw [hφ, hφ]
    have : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
    rw [this]
    calc z * (z * x * z) * z = (z * z) * x * (z * z) := by group
      _ = x := by rw [hz2]; group
  have hfix : ∀ x : E, φ x = x → x = 1 := by
    intro x hx
    have hx' : z * (x : H) * z⁻¹ = x := by rw [← hφ, hx]
    have hcomm : (x : H) * z = z * x := by
      calc (x : H) * z = (z * x * z⁻¹) * z := by rw [hx']
        _ = z * x := by group
    have := fixed_trivial C ρ hK z hlift hP13 hZnt x (hEK x.2) ((hE x).1 x.2).2.2 hcomm
    exact Subtype.ext this
  have hall : ∀ e : E, φ e = e⁻¹ := inv_of_fpf φ hinv hfix
  refine ⟨fun e he => ?_, fun a ha b hb => ?_⟩
  · have := congrArg Subtype.val (hall ⟨e, he⟩)
    simpa [hφ] using this
  · have := comm_of_inv φ hall ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this

/-- the p-part of an abelian normal subgroup -/
@[expose] def pPart (E : Subgroup H) (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEn : E.Normal) (p : ℕ) :
    Subgroup H where
  carrier := {e | e ∈ E ∧ ∃ k : ℕ, e ^ (p ^ k) = 1}
  one_mem' := ⟨E.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, k1, h1⟩ ⟨hb, k2, h2⟩
    refine ⟨E.mul_mem ha hb, k1 + k2, ?_⟩
    have hc : Commute a b := hcomm a ha b hb
    rw [hc.mul_pow]
    have e1 : a ^ (p ^ (k1 + k2)) = 1 := by
      rw [pow_add, pow_mul, h1, one_pow]
    have e2 : b ^ (p ^ (k1 + k2)) = 1 := by
      rw [add_comm, pow_add, pow_mul, h2, one_pow]
    rw [e1, e2, one_mul]
  inv_mem' := by
    rintro a ⟨ha, k, h⟩
    exact ⟨E.inv_mem ha, k, by rw [inv_pow, h, inv_one]⟩

end CFSG.LeanEval.Ore.M3B.KerQ
