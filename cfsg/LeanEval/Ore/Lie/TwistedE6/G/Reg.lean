module

public import LeanEval.Ore.Lie.TwistedE6.G.RegChar
public import CFSG.LieType.Steinberg.TwistedE6.Datum

/-!
# ²E₆: `exists_regular_e6t` (item I4), `q ≥ 7`

No torus element of the shape in `RegChar` is regular at `q = 5` (see `numerics/2e6_reg.py`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} {q : ℕ}

section Elt

variable (hθ : ∀ c, θ (θ c) = c) (hFr : ∀ c, θ c = c ^ q) {g : kˣ}

include hFr in
theorem map_theta_zpow (n : ℤ) : Units.map (θ : k →* k) (g ^ n) = g ^ (n * q) := by
  have hg : Units.map (θ : k →* k) g = g ^ q := Units.ext (by simp [hFr])
  rw [map_zpow, hg, ← zpow_natCast, ← zpow_mul, mul_comm]

include hFr in
theorem fixed_zpow (hord : orderOf g = q ^ 2 - 1) (hq : 1 ≤ q) (m : ℤ) :
    g ^ (m * ((q : ℤ) + 1)) ∈ fixedUnits θ := by
  rw [mem_fixedUnits]
  have h1 := congrArg Units.val (map_theta_zpow hFr (g := g) (m * ((q : ℤ) + 1)))
  rw [Units.coe_map] at h1
  refine h1.trans (congrArg Units.val ?_)
  have hN : g ^ ((q ^ 2 - 1 : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast, ← hord]; exact pow_orderOf_eq_one g
  have hN' : ((q ^ 2 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 1 := by
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub this]; ring
  rw [hN'] at hN
  have : g ^ (m * ((q : ℤ) + 1) * q) = g ^ (m * ((q : ℤ) + 1)) * (g ^ ((q : ℤ) ^ 2 - 1)) ^ m := by
    rw [← zpow_mul, ← zpow_add]; congr 1; ring
  rw [this, hN, one_zpow, mul_one]

end Elt

section Main

variable (hθ : ∀ c, θ (θ c) = c) (hFr : ∀ c, θ c = c ^ q) {g : kˣ}

include hθ hFr in
theorem exists_hG (hord : orderOf g = q ^ 2 - 1) (hq : 1 ≤ q) :
    ∃ h : fixedGroup k θ, (h : e6Data_valid.minGroup k) = HL (regList g q) ∧
      ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, h * x * h⁻¹ ∈ twistedRootGroup k θ β := by
  have ht1 := fixed_zpow hFr hord hq (g := g) (-3)
  have ht3 := fixed_zpow hFr hord hq (g := g) (-1)
  have e3 : g ^ ((-1 : ℤ) * ((q : ℤ) + 1)) = g ^ (-((q : ℤ) + 1)) := by congr 1; ring
  rw [e3] at ht3
  -- elements of `hHat`
  let x1 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 1) (g ^ (-3 * ((q : ℤ) + 1)))
  let x3 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 3) (g ^ (-((q : ℤ) + 1)))
  let x2 : e6Data_valid.minGroup k := hPairE θ (nd 2) (nd 4) (g ^ (-2 : ℤ))
  let x0 : e6Data_valid.minGroup k := hPairE θ (nd 0) (nd 5) (g ^ (-2 : ℤ))
  have hx1 : x1 ∈ hHatE k θ (nf 0) := ⟨⟨_, ht1⟩, rfl⟩
  have hx3 : x3 ∈ hHatE k θ (nf 1) := ⟨⟨_, ht3⟩, rfl⟩
  have hx2 : x2 ∈ hHatE k θ (nf 2) := ⟨_, rfl⟩
  have hx0 : x0 ∈ hHatE k θ (nf 3) := ⟨_, rfl⟩
  let a1 : fixedGroup k θ := ⟨x1, hHatE_le_fixedGroup θ hθ (nf 0) hx1⟩
  let a3 : fixedGroup k θ := ⟨x3, hHatE_le_fixedGroup θ hθ (nf 1) hx3⟩
  let a2 : fixedGroup k θ := ⟨x2, hHatE_le_fixedGroup θ hθ (nf 2) hx2⟩
  let a0 : fixedGroup k θ := ⟨x0, hHatE_le_fixedGroup θ hθ (nf 3) hx0⟩
  have m1 : a1 ∈ hHat k θ (nf 0) := Subgroup.mem_subgroupOf.2 hx1
  have m3 : a3 ∈ hHat k θ (nf 1) := Subgroup.mem_subgroupOf.2 hx3
  have m2 : a2 ∈ hHat k θ (nf 2) := Subgroup.mem_subgroupOf.2 hx2
  have m0 : a0 ∈ hHat k θ (nf 3) := Subgroup.mem_subgroupOf.2 hx0
  refine ⟨a1 * a3 * a2 * a0, ?_, fun β hβ x hx => ?_⟩
  · change x1 * x3 * x2 * x0 = HL (regList g q)
    simp only [x1, x3, x2, x0, HL, regList, hPairE, MonoidHom.coe_mk, OneHom.coe_mk,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_theta_zpow hFr, mul_assoc]
  · have e : a1 * a3 * a2 * a0 * x * (a1 * a3 * a2 * a0)⁻¹ =
        a1 * (a3 * (a2 * (a0 * x * a0⁻¹) * a2⁻¹) * a3⁻¹) * a1⁻¹ := by group
    rw [e]
    exact hHat_conj_mem θ _ hβ m1 (hHat_conj_mem θ _ hβ m3 (hHat_conj_mem θ _ hβ m2
      (hHat_conj_mem θ _ hβ m0 hx)))

theorem exists_generator_ord (hcard : Nat.card k = q ^ 2) :
    ∃ g : kˣ, orderOf g = q ^ 2 - 1 := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard]

/-- **I4.** For `q ≥ 7`, `|k| = q²`, `θ = Frob_q`, there is `h ∈ fixedGroup k θ` normalising `Pos`
and `Neg`, with trivial centraliser in each. -/
theorem exists_regular_e6t (hq : 7 ≤ q) (hθ : ∀ c, θ (θ c) = c) (hFr : ∀ c, θ c = c ^ q)
    (hcard : Nat.card k = q ^ 2) :
    ∃ h : fixedGroup k θ,
      (∀ u ∈ posUnipotent (twistedDatum k θ), h * u * h⁻¹ ∈ posUnipotent (twistedDatum k θ)) ∧
      (∀ u ∈ posUnipotent (twistedDatum k θ), h * u = u * h → u = 1) ∧
      (∀ v ∈ negUnipotent (twistedDatum k θ), h * v * h⁻¹ ∈ negUnipotent (twistedDatum k θ)) ∧
      (∀ v ∈ negUnipotent (twistedDatum k θ), h * v = v * h → v = 1) := by
  obtain ⟨g, hord⟩ := exists_generator_ord hcard
  obtain ⟨h, hh, hn⟩ := exists_hG hθ hFr hord (by omega)
  have hf : ∀ (η : ℤ) β, IsRoot .F4 β → 0 < η * ht β → ∀ x ∈ twistedRootGroup k θ β,
      h * x = x * h → x = 1 := fun η β hβ hη x hx hc =>
    root_fixed_trivial h hh hβ (fun α hα => charG_ne_one hq hord (mem_fibreList hβ hα).1) hη hx hc
  have hconj : ∀ S : Set (Fin (Tag.rank .F4) → ℤ), (∀ β ∈ S, IsRoot .F4 β) →
      ∀ p ∈ ⨆ β ∈ S, twistedRootGroup k θ β, h * p * h⁻¹ ∈ ⨆ β ∈ S, twistedRootGroup k θ β := by
    intro S hS
    have hle : (⨆ β ∈ S, twistedRootGroup k θ β) ≤
        (⨆ β ∈ S, twistedRootGroup k θ β).comap (MulAut.conj h).toMonoidHom :=
      iSup₂_le fun β hβ x hx => Subgroup.mem_comap.2
        (le_iSup₂ (f := fun β (_ : β ∈ S) => twistedRootGroup k θ β) β hβ (hn β (hS β hβ) x hx))
    exact fun p hp => hle hp
  have hpos : posUnipotent (twistedDatum k θ) =
      ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β}, twistedRootGroup k θ β := by
    unfold posUnipotent
    rw [twisted_setOf_pos_eq]
    rfl
  have hneg : negUnipotent (twistedDatum k θ) =
      ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ ht β < 0}, twistedRootGroup k θ β := by
    unfold negUnipotent
    rw [twisted_setOf_neg_eq]
    rfl
  refine ⟨h, fun p hp => ?_, fun p hp hc => ?_, fun p hp => ?_, fun p hp hc => ?_⟩
  · rw [hpos] at hp ⊢
    exact hconj {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β}
      (fun β (hβ : IsRoot .F4 β ∧ 0 < ht β) => hβ.1) p hp
  · rw [hpos] at hp
    refine centralizer_eq_one θ (η := 1) h hn (hf 1) ?_ hc
    simpa only [one_mul] using hp
  · rw [hneg] at hp ⊢
    exact hconj {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ ht β < 0}
      (fun β (hβ : IsRoot .F4 β ∧ ht β < 0) => hβ.1) p hp
  · rw [hneg] at hp
    refine centralizer_eq_one θ (η := -1) h hn (hf (-1)) ?_ hc
    have hset : {γ : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 γ ∧ ht γ < 0} =
        {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < -1 * ht β} := by
      ext γ; simp only [Set.mem_setOf_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rwa [hset] at hp

end Main

end CFSG.LeanEval.Ore.TwistedE6G
