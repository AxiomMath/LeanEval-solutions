module

public import LeanEval.Ore.Sporadic.B3B.H5Psi2

/-!
# H5a: counting — `C_G(t) = C'`, `ker Ψ̄ = ⟨t⟩`, `|S| = 3317760`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem card_Mod : Nat.card Mod = 6561 * Nat.card S := by
  let e : Mod ≃ V × S := ⟨fun x => (x.u, x.A), fun p => ⟨p.1, p.2⟩, fun x => rfl, fun p => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]
  congr 1
  simp [V, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

variable {G : Type*} [Group G] [Finite G] (D : ConjData G)

namespace ConjData

theorem t_cube : D.t ^ 3 = 1 := by
  rw [← D.ht, ← map_pow]
  have : (Heis.cen 1 : Heis frmA) ^ 3 = 1 := by
    refine Heis.ext ?_ ?_ <;> simp [pow_succ, Heis.mul_def, Heis.cen, Heis.one_def]
    decide
  rw [this, map_one]

theorem t_ne_one : D.t ≠ 1 := by
  intro h
  have : D.φ (Heis.cen 1) = D.φ 1 := by rw [D.ht, h, map_one]
  have := D.φinj this
  have := congrArg Heis.a this
  simp [Heis.cen, Heis.one_def] at this

theorem orderOf_t : orderOf D.t = 3 := by
  apply orderOf_eq_prime D.t_cube D.t_ne_one

theorem t_acts : D.Acts D.t 1 := by
  intro y
  rw [← D.ht]
  have e : D.φ (Heis.cen 1) * D.φ y * (D.φ (Heis.cen 1))⁻¹ = D.φ (Heis.cen 1 * y * (Heis.cen 1)⁻¹) := by
    simp [map_mul, map_inv]
  rw [e, Heis.cen_central, mul_inv_cancel_right]
  simp

theorem t_mem : D.t ∈ D.Act := ⟨1, D.t_acts⟩

theorem count (hC : Nat.card (Subgroup.centralizer ({D.t} : Set G)) ≤ 65303470080)
    (hSge : 3317760 ≤ Nat.card S) :
    D.Act = Subgroup.centralizer ({D.t} : Set G) ∧ Nat.card S = 3317760 ∧
      (∀ c : D.Act, D.Psi c = 1 ↔ (c : G) ∈ Subgroup.zpowers D.t) ∧
      Nat.card (Subgroup.centralizer ({D.t} : Set G)) = 65303470080 := by
  set K : Subgroup D.Act := D.Psi.ker with hK
  have hcard : Nat.card D.Act = Nat.card K * Nat.card Mod := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective D.Psi D.Psi_surjective).toEquiv]
    ring
  -- `t ∈ K`
  have htK : (⟨D.t, D.t_mem⟩ : D.Act) ∈ K := by
    rw [hK, MonoidHom.mem_ker]
    exact D.Psi_eq D.t_acts
  have hK3 : 3 ≤ Nat.card K := by
    have h1 : Subgroup.zpowers (⟨D.t, D.t_mem⟩ : D.Act) ≤ K := (Subgroup.zpowers_le).2 htK
    have h2 := Subgroup.card_le_of_le h1
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, D.orderOf_t] at h2
    exact h2
  have hle : D.Act ≤ Subgroup.centralizer ({D.t} : Set G) := D.Act_le_centralizer
  have hle2 := Subgroup.card_le_of_le hle
  rw [hcard, card_Mod] at hle2
  have hKS : Nat.card K * Nat.card S = 3 * 3317760 := by
    have h3 : Nat.card K * (6561 * Nat.card S) ≤ 65303470080 := le_trans hle2 hC
    have h4 : Nat.card K * Nat.card S ≤ 3 * 3317760 := by nlinarith
    have h5 : 3 * 3317760 ≤ Nat.card K * Nat.card S := by nlinarith
    exact le_antisymm h4 h5
  have hK_eq : Nat.card K = 3 := by nlinarith
  have hS_eq : Nat.card S = 3317760 := by nlinarith
  have hAct : Nat.card D.Act = 65303470080 := by rw [hcard, card_Mod, hK_eq, hS_eq]
  have hCeq : Nat.card (Subgroup.centralizer ({D.t} : Set G)) = 65303470080 :=
    le_antisymm hC (hAct ▸ Subgroup.card_le_of_le hle)
  refine ⟨Subgroup.eq_of_le_of_card_ge hle (by rw [hAct, hCeq]), hS_eq, ?_, hCeq⟩
  intro c
  have hzK : Subgroup.zpowers (⟨D.t, D.t_mem⟩ : D.Act) = K := by
    apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 htK)
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, D.orderOf_t, hK_eq]
  have : D.Psi c = 1 ↔ c ∈ K := by rw [hK, MonoidHom.mem_ker]
  rw [this, ← hzK]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

end ConjData

end CFSG.LeanEval.Ore.B3B
