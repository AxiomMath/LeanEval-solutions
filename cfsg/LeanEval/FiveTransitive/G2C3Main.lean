module

public import LeanEval.FiveTransitive.G2C3Heis
public import LeanEval.FiveTransitive.LieBSL2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] (D : HD K F)

/-- The radical. -/
@[expose] def Ez : Subgroup K := D.ι.range
/-- The centre `Z`. -/
@[expose] def Zz : Subgroup K := D.z.range
/-- The larger central subgroup `A = ⟨x₁, x₂, z⟩`. -/
@[expose] def Az : Subgroup K := D.projP.ker.map D.ι

theorem ι_Zc (c : F) : D.ι (⟨0, 0, c⟩, 1) = D.Zc c := by
  rw [ι_apply]
  simp [ιH, ιR, X_zero]

theorem Zc_mem_Az (c : F) : D.Zc c ∈ D.Az := by
  refine ⟨(⟨0, 0, c⟩, 1), ?_, D.ι_Zc c⟩
  show _ ∈ D.projP.ker
  rw [MonoidHom.mem_ker]; rfl

theorem Zz_le_Az : D.Zz ≤ D.Az := by
  rintro _ ⟨c, rfl⟩
  exact D.Zc_mem_Az (Multiplicative.toAdd c)

theorem Az_le_Ez : D.Az ≤ D.Ez := Subgroup.map_le_range _ _

theorem Zz_le_Ez : D.Zz ≤ D.Ez := D.Zz_le_Az.trans D.Az_le_Ez

theorem ι_comm (p p' : Heis3 F (-D.ε) × Multiplicative (F × F)) :
    D.ι p * D.ι p' * (D.ι p)⁻¹ * (D.ι p')⁻¹ =
      D.Zc ((-D.ε) * (p.1.b * p'.1.a - p'.1.b * p.1.a)) := by
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  have : p * p' * p⁻¹ * p'⁻¹ = (⟨0, 0, (-D.ε) * (p.1.b * p'.1.a - p'.1.b * p.1.a)⟩, 1) := by
    refine Prod.ext ?_ ?_
    · simpa using Heis3.comm_eq p.1 p'.1
    · simp [mul_comm]
  rw [this, D.ι_Zc]

theorem comm_mem_Zz {e e' : K} (he : e ∈ D.Ez) (he' : e' ∈ D.Ez) :
    e * e' * e⁻¹ * e'⁻¹ ∈ D.Zz := by
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  rw [D.ι_comm]
  exact ⟨_, rfl⟩

theorem central_Ez {e z : K} (he : e ∈ D.Ez) (hz : z ∈ D.Zz) : e * z * e⁻¹ = z := by
  obtain ⟨p, rfl⟩ := he
  obtain ⟨c, rfl⟩ := hz
  have h := D.ι_comm p (⟨0, 0, Multiplicative.toAdd c⟩, 1)
  have h2 : D.Zc ((-D.ε) * (p.1.b * (0 : F) - (0 : F) * p.1.a)) = 1 := by
    simp [Zc_zero]
  rw [h2] at h
  have hz' : D.ι (⟨0, 0, Multiplicative.toAdd c⟩, 1) = D.z c := by
    rw [D.ι_Zc]; rfl
  rw [hz'] at h
  exact (mul_inv_eq_one.mp h)


section Card

variable [Fintype F]

@[expose] def heis3_equiv (κ : F) : Heis3 F κ ≃ F × F × F where
  toFun h := (h.a, h.b, h.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv h := by cases h; rfl
  right_inv t := rfl

instance (κ : F) : Finite (Heis3 F κ) := Finite.of_equiv _ (heis3_equiv κ).symm

theorem card_heis3 (κ : F) : Nat.card (Heis3 F κ) = Fintype.card F ^ 3 := by
  rw [Nat.card_congr (heis3_equiv κ)]
  simp [Nat.card_prod, Nat.card_eq_fintype_card, pow_succ]; ring

theorem card_P : Nat.card (Heis3 F (-D.ε) × Multiplicative (F × F)) = Fintype.card F ^ 5 := by
  rw [Nat.card_prod, card_heis3]
  have : Nat.card (Multiplicative (F × F)) = Fintype.card F ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_eq_fintype_card, pow_two]
  rw [this]; ring

theorem card_Zz (hz : Function.Injective D.z) : Nat.card D.Zz = Fintype.card F := by
  have := Nat.card_congr (MonoidHom.ofInjective hz).toEquiv
  rw [Zz, ← this]
  simp [Nat.card_eq_fintype_card]

theorem ι_injective [Finite K] (hE : Nat.card D.Ez = Fintype.card F ^ 5) : Function.Injective D.ι := by
  have h := Subgroup.card_ker_mul_card_range D.ι
  rw [card_P] at h
  change Nat.card D.ι.ker * Nat.card D.Ez = _ at h
  rw [hE] at h
  have hq : 0 < Fintype.card F ^ 5 := by positivity
  have : Nat.card D.ι.ker = 1 := by
    have := Nat.eq_of_mul_eq_mul_right hq (show Nat.card D.ι.ker * Fintype.card F ^ 5 = 1 * Fintype.card F ^ 5 by
      rw [h]; ring)
    exact this
  rw [Subgroup.card_eq_one] at this
  exact (MonoidHom.ker_eq_bot_iff _).mp this


theorem card_ker_projP : Nat.card D.projP.ker = Fintype.card F ^ 3 := by
  have h := Subgroup.card_ker_mul_card_range D.projP
  have hr : D.projP.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨(⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, 0⟩, 1), rfl⟩
  have hc : Nat.card D.projP.range = Fintype.card F ^ 2 := by
    rw [hr, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_prod, Nat.card_eq_fintype_card, pow_two]
  rw [hc, card_P] at h
  have hq : 0 < Fintype.card F ^ 2 := by positivity
  have : Nat.card D.projP.ker * Fintype.card F ^ 2 = Fintype.card F ^ 3 * Fintype.card F ^ 2 := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hq this

theorem card_Az [Finite K] (hE : Nat.card D.Ez = Fintype.card F ^ 5) :
    Nat.card D.Az = Fintype.card F ^ 3 := by
  rw [Az, Subgroup.card_map_of_injective (D.ι_injective hE), card_ker_projP]

end Card

end HD

end CFSG.Applications.LeanEval.FiveTransitive
