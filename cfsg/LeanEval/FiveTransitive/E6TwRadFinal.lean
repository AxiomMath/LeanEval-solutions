module

public import LeanEval.FiveTransitive.E6TwRad9
public import LeanEval.FiveTransitive.E6TwTorus
public import LeanEval.FiveTransitive.G2RadField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Kn

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ2 : ∀ c, σ (σ c) = c)
  (hne : σ ≠ RingHom.id K)
include hσ2 hne

/-- the normaliser of `Z` in `G = ²E₆(q)`. -/
@[expose] noncomputable def Kn : Subgroup (G σ) := Subgroup.normalizer ((zG σ hσ2 hne).range : Set (G σ))

theorem mem_Kn_of_commute {g : G σ} (hg : ∀ c, Commute g (zG σ hσ2 hne c)) :
    g ∈ Kn σ hσ2 hne := by
  rw [Kn, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, rfl⟩
    rw [(hg d).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have : h = zG σ hσ2 hne d := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * zG σ hσ2 hne d * g := by rw [← hd]
        _ = zG σ hσ2 hne d := by
          rw [mul_assoc, (hg d).symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ⟨d, this.symm⟩

@[expose] noncomputable def xK (i : I) : Multiplicative (VT σ i) →* Kn σ hσ2 hne :=
  (xT σ hσ2 hne i).codRestrict (Kn σ hσ2 hne) fun a =>
    mem_Kn_of_commute σ hσ2 hne fun c => xT_zG_commute σ hσ2 hne i a c

@[expose] noncomputable def zK : Multiplicative (F0 σ) →* Kn σ hσ2 hne :=
  (zG σ hσ2 hne).codRestrict (Kn σ hσ2 hne) fun c => Subgroup.le_normalizer ⟨c, rfl⟩

theorem coe_zK (c : Multiplicative (F0 σ)) :
    ((zK σ hσ2 hne c : Kn σ hσ2 hne) : G σ) = zG σ hσ2 hne c := rfl

theorem zK_injective : Function.Injective (zK σ hσ2 hne) := by
  intro a b h
  apply zG_injective σ hσ2 hne
  rw [← coe_zK, ← coe_zK, h]

theorem zK_normal : Subgroup.Normal (MonoidHom.range (zK σ hσ2 hne)) := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨d, rfl⟩ := hn
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (zG σ hσ2 hne d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  exact ⟨d', Subtype.ext hd'⟩

/-- Torus scaling inside `Kn`. -/
theorem torus_Kn
    (htor : ∀ lam : K, lam ≠ 0 → σ lam = lam → ∃ g ∈ G σ, ∀ c : K,
      g * pinnedX TwistTag.E6.tag K theta c * g⁻¹ = pinnedX TwistTag.E6.tag K theta (lam * c))
    (lam : (F0 σ)ˣ) :
    ∃ k : Kn σ hσ2 hne, ∀ c : F0 σ,
      k * zK σ hσ2 hne (Multiplicative.ofAdd c) * k⁻¹ =
        zK σ hσ2 hne (Multiplicative.ofAdd ((lam : F0 σ) * c)) := by
  have hl0 : ((lam : F0 σ) : K) ≠ 0 := by
    intro h; exact lam.ne_zero (Subtype.ext h)
  obtain ⟨g, hg, hk0⟩ := htor _ hl0 (hF0 σ _)
  have hk : ∀ c : F0 σ, (⟨g, hg⟩ : G σ) * zG σ hσ2 hne (Multiplicative.ofAdd c) *
      (⟨g, hg⟩ : G σ)⁻¹ = zG σ hσ2 hne (Multiplicative.ofAdd ((lam : F0 σ) * c)) := fun c =>
    Subtype.ext (by
      change g * pinnedX TwistTag.E6.tag K theta (uθ σ hne * (c : K)) * g⁻¹ =
        pinnedX TwistTag.E6.tag K theta (uθ σ hne * (((lam : F0 σ) * c : F0 σ) : K))
      rw [hk0, Subfield.coe_mul]
      congr 1
      ring)
  have hmem : (⟨g, hg⟩ : G σ) ∈ Kn σ hσ2 hne := by
    rw [Kn, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨d, rfl⟩
      rw [← ofAdd_toAdd d, hk]
      exact ⟨_, rfl⟩
    · rintro ⟨d, hd⟩
      have hinv : (lam : F0 σ) * ((lam⁻¹ : (F0 σ)ˣ) : F0 σ) = 1 := by simp
      have e : (⟨g, hg⟩ : G σ) * zG σ hσ2 hne (Multiplicative.ofAdd (((lam⁻¹ : (F0 σ)ˣ) : F0 σ) *
          Multiplicative.toAdd d)) * (⟨g, hg⟩ : G σ)⁻¹ =
            (⟨g, hg⟩ : G σ) * h * (⟨g, hg⟩ : G σ)⁻¹ := by
        rw [hk, ← mul_assoc, hinv, one_mul, ofAdd_toAdd, hd]
      have := mul_left_cancel (mul_right_cancel e)
      exact ⟨_, this⟩
  exact ⟨⟨⟨g, hg⟩, hmem⟩, fun c => Subtype.ext (hk c)⟩

theorem orbit_bound_Kn {q : ℕ} (hqF : Nat.card (F0 σ) = q) (hK : Nat.card K = q ^ 2)
    (htor : ∀ lam : K, lam ≠ 0 → σ lam = lam → ∃ g ∈ G σ, ∀ c : K,
      g * pinnedX TwistTag.E6.tag K theta c * g⁻¹ = pinnedX TwistTag.E6.tag K theta (lam * c))
    {Ω : Type} [Finite Ω] [MulAction (G σ) Ω]
    (hfaith : ∀ g : G σ, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, q ^ 11 ≤ (MulAction.orbit (G σ) y).ncard := by
  classical
  haveI : Finite (G σ) := inferInstance
  haveI : Finite (Kn σ hσ2 hne) := inferInstance
  haveI : Fintype (F0 σ) := Fintype.ofFinite _
  haveI : (zK σ hσ2 hne).range.Normal := zK_normal σ hσ2 hne
  obtain ⟨y, hy⟩ := radical_orbit_bound_V (K := Kn σ hσ2 hne) (Ω := Ω) (F := F0 σ) (I := I)
    parI parI_parI (V := VT σ) (xK σ hσ2 hne) (zK σ hσ2 hne) (zK_injective σ hσ2 hne)
    (bT σ hσ2 hne) (bT_nd σ hσ2 hne)
    (fun i a c => Subtype.ext (comm_xT σ hσ2 hne i a c))
    (fun i j h a c => Subtype.ext (comm_xT_ne σ hσ2 hne i j h a c))
    (fun i a c => Subtype.ext (xT_zG_commute σ hσ2 hne i a c).eq)
    (Subgroup.closure (Set.range (zK σ hσ2 hne) ∪ ⋃ i, Set.range (xK σ hσ2 hne i))) rfl
    (fun g hg => Subtype.ext (hfaith g.1 hg))
    (fun Z0 h0 hne0 => card_le_card_conj_of_scaling (zK σ hσ2 hne) (zK_injective σ hσ2 hne)
      (torus_Kn σ hσ2 hne htor) Z0 h0 hne0)
    (q ^ 10) (by
      rw [Fintype.prod_sum_type]
      change q ^ 10 * q ^ 10 = (∏ _j : Fin 8, Nat.card (F0 σ)) * ∏ _o : Fin 6, Nat.card K
      rw [Finset.prod_const, Finset.prod_const, hqF, hK]
      simp only [Finset.card_univ, Fintype.card_fin]
      ring)
  refine ⟨y, ?_⟩
  have h5 : q ^ 11 ≤ (MulAction.orbit (Kn σ hσ2 hne) y).ncard := by
    have : Fintype.card (F0 σ) = q := by rw [← Nat.card_eq_fintype_card]; exact hqF
    rw [this] at hy
    calc q ^ 11 = q * q ^ 10 := by ring
      _ ≤ _ := hy
  refine h5.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : G σ), rfl⟩

end Kn

end E6Tw

/-- **Orbit bound for `²E₆(q)`.**  Every faithful action of the fixed-point root group
`graphFixedRootGroup TwistTag.E6 K σ` (`|K| = q²`, `σ = (·)^q`) on a finite set has an orbit of size
at least `q¹¹`.  Valid in every characteristic. -/
theorem e6tw_orbit_ge {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 2) (hσ : ∀ c, σ c = c ^ q) {Ω : Type} [Finite Ω]
    [MulAction (graphFixedRootGroup TwistTag.E6 K σ.toRingHom) Ω]
    (hfaith : ∀ g : graphFixedRootGroup TwistTag.E6 K σ.toRingHom, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, q ^ 11 ≤ (MulAction.orbit (graphFixedRootGroup TwistTag.E6 K σ.toRingHom) y).ncard := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hσ' : ∀ c, σ.toRingHom c = c ^ q := hσ
  have hσ2 := E6Tw.sigma_sq σ.toRingHom hK hσ'
  have hne := E6Tw.sigma_ne_id σ.toRingHom hq hK hσ'
  have hF := E6Tw.card_fixedField σ.toRingHom hq hK hσ'
  exact E6Tw.orbit_bound_Kn σ.toRingHom hσ2 hne hF hK
    (fun lam h0 hl => e6tw_torus_scaling σ hq hK hσ lam h0 hl) hfaith

end CFSG.Applications.LeanEval.FiveTransitive
