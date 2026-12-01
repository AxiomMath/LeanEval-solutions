module

public import LeanEval.FiveTransitive.Heis2R

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

/-- Heisenberg data inside an ambient group `G0`: `Z ≤ E ≤ Kg`, `Z` the centre-like subgroup of order `q`,
`E` of order `q M²` with commutators in `Z`, `E/Z` irreducible under `Kg`, isotropic subgroups small, and
proper overgroups of `E` in `Kg` of relative index `≥ R`. -/
structure HeisData {G0 : Type} [Group G0] (Kg E Z : Subgroup G0) (q M R : ℕ) : Prop where
  ZE : Z ≤ E
  EK : E ≤ Kg
  normE : ∀ k ∈ Kg, ∀ x ∈ E, k * x * k⁻¹ ∈ E
  normZ : ∀ k ∈ Kg, ∀ x ∈ Z, k * x * k⁻¹ ∈ Z
  cardZ : Nat.card Z = q
  cardE : Nat.card E = q * M * M
  comm : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z
  central : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z
  iso : ∀ Z0 : Subgroup G0, Z0 ≤ Z → Z0 ≠ Z → ∀ A : Subgroup G0, A ≤ E →
    (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z)
  irr : ∀ A : Subgroup G0, Z ≤ A → A ≤ E → (∀ k ∈ Kg, ∀ a ∈ A, k * a * k⁻¹ ∈ A) → A = Z ∨ A = E
  ovr : ∀ K' : Subgroup G0, E ≤ K' → K' ≤ Kg → K' ≠ Kg → R ≤ K'.relIndex Kg

/-- **Orbit bound from Heisenberg data.** `Kg` acts faithfully on a finite set `Ω`. -/
theorem HeisData.orbit_bound {G0 : Type} [Group G0] [Finite G0] {Kg E Z : Subgroup G0} {q M R : ℕ}
    (hd : HeisData Kg E Z q M R) (hq : 2 ≤ q) (hqM : q ≤ M) (hR1 : 1 ≤ R) (hRM : R ≤ M)
    {Ω : Type} [MulAction ↥Kg Ω] [FaithfulSMul ↥Kg Ω] [Finite Ω] :
    ∃ y : Ω, 2 * R * M ≤ (orbit ↥Kg y).ncard := by
  classical
  set E' : Subgroup ↥Kg := E.subgroupOf Kg with hE'
  set Z' : Subgroup ↥Kg := Z.subgroupOf Kg with hZ'
  have hZK : Z ≤ Kg := hd.ZE.trans hd.EK
  haveI hEn : E'.Normal := ⟨fun x hx g => by
    rw [hE', Subgroup.mem_subgroupOf] at hx ⊢
    exact hd.normE g g.2 x hx⟩
  haveI hZn : Z'.Normal := ⟨fun x hx g => by
    rw [hZ', Subgroup.mem_subgroupOf] at hx ⊢
    exact hd.normZ g g.2 x hx⟩
  have hcE : Nat.card E' = Nat.card E := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hd.EK).toEquiv
  have hcZ : Nat.card Z' = Nat.card Z := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv
  have hisoK : ∀ Z0 : Subgroup ↥Kg, Z0 ≤ Z' → Z0 ≠ Z' → ∀ A : Subgroup ↥Kg, A ≤ E' →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z') := by
    intro Z0' hZ0' hZ0ne A' hA'E hcomm
    have hmapZ : Z'.map Kg.subtype = Z := Subgroup.map_subgroupOf_eq_of_le hZK
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have h1 := hd.iso (Z0'.map Kg.subtype) (hmapZ ▸ Subgroup.map_mono hZ0')
      (fun h => hZ0ne (by
        have := Subgroup.map_injective hinj (h.trans hmapZ.symm)
        exact this))
      (A'.map Kg.subtype) (hmapE ▸ Subgroup.map_mono hA'E)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a * b * a⁻¹ * b⁻¹, hcomm a ha b hb, by simp⟩)
    rw [Subgroup.card_map_of_injective hinj, ← hmapZ, ← Subgroup.map_inf_eq _ _ _ hinj,
      Subgroup.card_map_of_injective hinj] at h1
    exact h1
  have hirrK : ∀ A : Subgroup ↥Kg, Z' ≤ A → A ≤ E' → A.Normal → A = Z' ∨ A = E' := by
    intro A' hZA hAE hAn
    have hmapZ : Z'.map Kg.subtype = Z := Subgroup.map_subgroupOf_eq_of_le hZK
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have h1 := hd.irr (A'.map Kg.subtype) (hmapZ ▸ Subgroup.map_mono hZA) (hmapE ▸ Subgroup.map_mono hAE)
      (by
        rintro k hk _ ⟨a, ha, rfl⟩
        exact ⟨⟨k, hk⟩ * a * ⟨k, hk⟩⁻¹, hAn.conj_mem a ha ⟨k, hk⟩, by simp⟩)
    rcases h1 with h | h
    · left
      exact Subgroup.map_injective hinj (h.trans hmapZ.symm)
    · right
      exact Subgroup.map_injective hinj (h.trans hmapE.symm)
  have hLK : ∀ K' : Subgroup ↥Kg, E' ≤ K' → K' ≠ ⊤ → R ≤ K'.index := by
    intro K' hEK' hK'top
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have hsub : K'.map Kg.subtype ≤ Kg := by rintro _ ⟨k, -, rfl⟩; exact k.2
    have h1 := hd.ovr (K'.map Kg.subtype) (hmapE ▸ Subgroup.map_mono hEK') hsub
      (fun h => hK'top (by
        apply Subgroup.map_injective hinj
        rw [h, Subgroup.map_top, Subgroup.range_subtype]))
    have h2 : (K'.map Kg.subtype).subgroupOf Kg = K' := Subgroup.comap_map_eq_self_of_injective hinj K'
    rw [Subgroup.relIndex, h2] at h1
    exact h1
  obtain ⟨y, hy⟩ := heis2R_orbit_bound (K := ↥Kg) (Ω := Ω) E' Z'
    (fun x hx => by rw [hZ', Subgroup.mem_subgroupOf] at hx; rw [hE', Subgroup.mem_subgroupOf]; exact hd.ZE hx)
    q M (by rw [hcZ, hd.cardZ]) hq R hR1 hRM (by rw [hcE, hd.cardE]) hqM
    (fun a ha b hb => by
      rw [hE', Subgroup.mem_subgroupOf] at ha hb
      rw [hZ', Subgroup.mem_subgroupOf]
      exact hd.comm _ ha _ hb)
    (fun e he z hz => by
      rw [hE', Subgroup.mem_subgroupOf] at he
      rw [hZ', Subgroup.mem_subgroupOf] at hz
      apply Subtype.ext
      exact hd.central _ he _ hz)
    hisoK hirrK hLK
  exact ⟨y, hy⟩

end CFSG.Applications.LeanEval.FiveTransitive
