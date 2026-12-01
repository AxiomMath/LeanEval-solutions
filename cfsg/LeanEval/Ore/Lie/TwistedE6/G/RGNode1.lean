module

public import LeanEval.Ore.Lie.TwistedE6.G.RGTwisted
public import LeanEval.Ore.Lie.TwistedE6.G.RG1
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviInputs

/-!
# ²E₆: twisted RG, glue at the removed relative node `1` (Levi `A₁(q) × A₂(q²)`)

* `rg_coset_of_rg1`: for any removed node, `hgauss` of `rg_coset_mem_commutatorSet` is *discharged* from
  `rg1_e6t_explicit` (only `3 ≤ |A_j|` is needed), given `NegLN i, PosLN i ≤ G1`.
* node `1`: `M = SL₂(F_q) × SL₃(F_{q²})`, `Π : M →* fixedGroup` (`ρ · ψ`, commuting factors),
  `G1node1 = range Π ≤ LeviN 1` containing `NegLN 1`, `PosLN 1`.  The covering hypothesis of the coset
  datum then splits into the two matrix statements `Node1MatCover`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Chevalley Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- **`hgauss` from RG1.** -/
theorem rg_coset_of_rg1 (i : Fin (Tag.rank .F4)) (h3 : ∀ j, 3 ≤ Nat.card (Apar θ j))
    (G1 : Subgroup (fixedGroup k θ)) (hG1 : G1 ≤ LeviN k θ i hθ)
    (hneg : NegLN k θ i ≤ G1) (hpos : PosLN k θ i ≤ G1) (g : fixedGroup k θ)
    (hdatum : ∀ t ∈ Tor hθ, ∃ (a b S D ω : fixedGroup k θ) (ε : ℤ),
      a ∈ LeviN k θ i hθ ∧ b ∈ LeviN k θ i hθ ∧
      (∀ w ∈ LeviN k θ i hθ, a * w = w * a) ∧ (∀ w ∈ LeviN k θ i hθ, b * w = w * b) ∧
      S ∈ G1 ∧ D ∈ G1 ∧ t = a * b * D ∧
      (∀ z ∈ NegRadN k θ i 1, (a * S) * z = z * (a * S) → z = 1) ∧
      (∀ z ∈ RadN k θ i 1, (b * S ^ ε) * z = z * (b * S ^ ε) → z = 1) ∧
      ω * (a * S)⁻¹ * ω⁻¹ = b * S ^ ε ∧
      ∀ A ∈ G1, ∃ P ∈ G1, ∃ Q ∈ G1, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  obtain ⟨kk, x, hx, v, hv, T, hT, u, hu, y, hy, he⟩ := rg1_e6t_explicit hθ i h3 g
  exact rg_coset_mem_commutatorSet hθ i G1 (Tor hθ) hG1 g
    ⟨kk, x, hx, v, hneg hv, T, hT, u, hpos hu, y, hy, he⟩ hdatum

/-- the Levi group `SL₂(F_q) × SL₃(k)` at the removed node `1` -/
abbrev Node1M (θ : k →+* k) : Type := SL(2, Apar θ j3) × SL(3, k)

/-- `Π (M, g) = ρ(M) · ψ(g)` -/
@[expose] def Node1Pi : Node1M θ →* fixedGroup k θ :=
  MonoidHom.noncommCoprod (rho hθ j3) (psiLevi θ hθ) (fun M g => commute_rho_psi hθ M g)

theorem Node1Pi_apply (x : Node1M θ) : Node1Pi hθ x = rho hθ j3 x.1 * psiLevi θ hθ x.2 :=
  MonoidHom.noncommCoprod_apply _ _ _ _

/-- the semisimple part of the Levi -/
@[expose] def G1node1 : Subgroup (fixedGroup k θ) := (Node1Pi hθ).range

theorem G1node1_le_leviN : G1node1 hθ ≤ LeviN k θ ⟨1, by decide⟩ hθ := by
  rintro _ ⟨x, rfl⟩
  rw [Node1Pi_apply]
  exact mul_mem (rho_mem_LeviP hθ x.1) (psi_mem_LeviP hθ x.2)

theorem negLN_node1_le : NegLN k θ ⟨1, by decide⟩ ≤ G1node1 hθ := by
  intro v hv
  obtain ⟨x, hx, L, hL, rfl⟩ := negL_decomp hθ (NegL_eq_NegLN (k := k) (θ := θ) ▸ hv)
  obtain ⟨a, rfl⟩ := exists_yy hθ x hx
  exact ⟨(vSL a, L), by rw [Node1Pi_apply]; rfl⟩

theorem posLN_node1_le : PosLN k θ ⟨1, by decide⟩ ≤ G1node1 hθ := by
  intro u hu
  obtain ⟨x, hx, U, hU, rfl⟩ := posL_decomp hθ (PosL_eq_PosLN (k := k) (θ := θ) ▸ hu)
  obtain ⟨a, rfl⟩ := exists_xx hθ x hx
  exact ⟨(uSL a, U), by rw [Node1Pi_apply]; rfl⟩

/-- **The pure matrix input** on `SL₂(F_q) × SL₃(k)`: `S = (S₂, S₃)`, `ε` such that every matrix is a
product `P S P⁻¹ · Q S^ε Q⁻¹`, componentwise. -/
@[expose] def Node1MatCover (S : Node1M θ) (ε : ℤ) : Prop :=
  (∀ A : SL(2, Apar θ j3), ∃ P Q : SL(2, Apar θ j3), A = P * S.1 * P⁻¹ * (Q * S.1 ^ ε * Q⁻¹)) ∧
  (∀ A : SL(3, k), ∃ P Q : SL(3, k), A = P * S.2 * P⁻¹ * (Q * S.2 ^ ε * Q⁻¹))

theorem node1_cover_of_mat {S : Node1M θ} {ε : ℤ} (h : Node1MatCover S ε) :
    ∀ A ∈ G1node1 hθ, ∃ P ∈ G1node1 hθ, ∃ Q ∈ G1node1 hθ,
      A = P * Node1Pi hθ S * P⁻¹ * (Q * (Node1Pi hθ S) ^ ε * Q⁻¹) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨P2, Q2, h2⟩ := h.1 x.1
  obtain ⟨P3, Q3, h3⟩ := h.2 x.2
  refine ⟨Node1Pi hθ (P2, P3), ⟨_, rfl⟩, Node1Pi hθ (Q2, Q3), ⟨_, rfl⟩, ?_⟩
  have hx : x = (P2, P3) * S * (P2, P3)⁻¹ * ((Q2, Q3) * S ^ ε * (Q2, Q3)⁻¹) := by
    refine Prod.ext ?_ ?_
    · simpa using h2
    · simpa using h3
  conv_lhs => rw [hx]
  simp only [map_mul, map_inv, map_zpow]

end CFSG.LeanEval.Ore.TwistedE6Core
