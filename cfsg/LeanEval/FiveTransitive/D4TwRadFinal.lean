module

public import LeanEval.FiveTransitive.D4TwRad12
public import LeanEval.FiveTransitive.D4TwTorus
public import LeanEval.FiveTransitive.G2RadField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Kn

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ3 : ∀ c, σ (σ (σ c)) = c)

/-- the normaliser of `Z = x_θ(F_q)` in `G = ³D₄(q)`. -/
noncomputable def Kn : Subgroup (G σ) := Subgroup.normalizer ((zG σ hσ3).range : Set (G σ))

theorem mem_Kn_of_commute {g : G σ} (hg : ∀ c, Commute g (zG σ hσ3 c)) : g ∈ Kn σ hσ3 := by
  rw [Kn, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, rfl⟩
    rw [(hg d).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have : h = zG σ hσ3 d := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * zG σ hσ3 d * g := by rw [← hd]
        _ = zG σ hσ3 d := by rw [mul_assoc, (hg d).symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ⟨d, this.symm⟩

noncomputable def xK (i : Fin 4) : Multiplicative (VT σ i) →* Kn σ hσ3 :=
  (xT σ hσ3 i).codRestrict (Kn σ hσ3) fun a =>
    mem_Kn_of_commute σ hσ3 fun c => xT_zG_commute σ hσ3 i a c

noncomputable def zK : Multiplicative (F0 σ) →* Kn σ hσ3 :=
  (zG σ hσ3).codRestrict (Kn σ hσ3) fun c => Subgroup.le_normalizer ⟨c, rfl⟩

theorem zK_injective : Function.Injective (zK σ hσ3) := by
  intro a b h
  exact zG_injective σ hσ3 (congrArg Subtype.val h)

theorem zK_normal : (zK σ hσ3).range.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨d, rfl⟩ := hn
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (zG σ hσ3 d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  exact ⟨d', Subtype.ext hd'⟩

variable (hne : σ ≠ RingHom.id K)

omit hσ3 in
theorem F0_finite : Finite (F0 σ) := inferInstance

/-- Torus scaling inside `Kn`. -/
theorem torus_Kn
    (htor : ∀ lam : K, lam ≠ 0 → σ lam = lam → ∃ g ∈ G σ, ∀ c : K,
      g * pinnedX TwistTag.D4.tag K theta c * g⁻¹ = pinnedX TwistTag.D4.tag K theta (lam * c))
    (lam : (F0 σ)ˣ) :
    ∃ k : Kn σ hσ3, ∀ c : F0 σ,
      k * zK σ hσ3 (Multiplicative.ofAdd c) * k⁻¹ =
        zK σ hσ3 (Multiplicative.ofAdd ((lam : F0 σ) * c)) := by
  have hl0 : ((lam : F0 σ) : K) ≠ 0 := by
    intro h; exact lam.ne_zero (Subtype.ext h)
  obtain ⟨g, hg, hk0⟩ := htor _ hl0 (hF0 σ _)
  have hk : ∀ c : F0 σ, (⟨g, hg⟩ : G σ) * zG σ hσ3 (Multiplicative.ofAdd c) * (⟨g, hg⟩ : G σ)⁻¹ =
      zG σ hσ3 (Multiplicative.ofAdd ((lam : F0 σ) * c)) := fun c => Subtype.ext (hk0 c)
  -- the inverse scaling
  have hl0' : (((lam⁻¹ : (F0 σ)ˣ) : F0 σ) : K) ≠ 0 := by
    intro h; exact (lam⁻¹).ne_zero (Subtype.ext h)
  have hmem : (⟨g, hg⟩ : G σ) ∈ Kn σ hσ3 := by
    rw [Kn, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨d, rfl⟩
      rw [← ofAdd_toAdd d, hk]
      exact ⟨_, rfl⟩
    · rintro ⟨d, hd⟩
      have hinv : (lam : F0 σ) * ((lam⁻¹ : (F0 σ)ˣ) : F0 σ) = 1 := by simp
      have e : (⟨g, hg⟩ : G σ) * zG σ hσ3 (Multiplicative.ofAdd (((lam⁻¹ : (F0 σ)ˣ) : F0 σ) *
          Multiplicative.toAdd d)) * (⟨g, hg⟩ : G σ)⁻¹ = (⟨g, hg⟩ : G σ) * h * (⟨g, hg⟩ : G σ)⁻¹ := by
        rw [hk, ← mul_assoc, hinv, one_mul, ofAdd_toAdd, hd]
      have := mul_left_cancel (mul_right_cancel e)
      exact ⟨_, this⟩
  exact ⟨⟨⟨g, hg⟩, hmem⟩, fun c => Subtype.ext (hk c)⟩

include hσ3 hne in
theorem orbit_bound_Kn {q : ℕ} (hqF : Nat.card (F0 σ) = q) (hK : Nat.card K = q ^ 3)
    (htor : ∀ lam : K, lam ≠ 0 → σ lam = lam → ∃ g ∈ G σ, ∀ c : K,
      g * pinnedX TwistTag.D4.tag K theta c * g⁻¹ = pinnedX TwistTag.D4.tag K theta (lam * c))
    {Ω : Type} [Finite Ω] [MulAction (G σ) Ω]
    (hfaith : ∀ g : G σ, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, q ^ 5 ≤ (MulAction.orbit (G σ) y).ncard := by
  classical
  haveI : Finite (G σ) := inferInstance
  haveI : Finite (Kn σ hσ3) := inferInstance
  haveI : Fintype (F0 σ) := Fintype.ofFinite _
  haveI : (zK σ hσ3).range.Normal := zK_normal σ hσ3
  obtain ⟨y, hy⟩ := radical_orbit_bound_V (K := Kn σ hσ3) (Ω := Ω) (F := F0 σ) (I := Fin 4)
    par4 par4_par4 (V := VT σ) (xK σ hσ3) (zK σ hσ3) (zK_injective σ hσ3) (bT σ hσ3)
    (bT_nd σ hσ3 hne)
    (fun i a c => Subtype.ext (comm_xT σ hσ3 i a c))
    (fun i j h a c => Subtype.ext (comm_xT_ne σ hσ3 i j h a c))
    (fun i a c => Subtype.ext (xT_zG_commute σ hσ3 i a c).eq)
    (Subgroup.closure (Set.range (zK σ hσ3) ∪ ⋃ i, Set.range (xK σ hσ3 i))) rfl
    (fun g hg => Subtype.ext (hfaith g.1 hg))
    (fun Z0 h0 hne0 => card_le_card_conj_of_scaling (zK σ hσ3) (zK_injective σ hσ3)
      (torus_Kn σ hσ3 htor) Z0 h0 hne0)
    (q ^ 4) (by
      rw [Fin.prod_univ_four]
      change q ^ 4 * q ^ 4 = Nat.card (F0 σ) * Nat.card (F0 σ) * Nat.card K * Nat.card K
      rw [hqF, hK]; ring)
  refine ⟨y, ?_⟩
  have h5 : q ^ 5 ≤ (MulAction.orbit (Kn σ hσ3) y).ncard := by
    have : Fintype.card (F0 σ) = q := by rw [← Nat.card_eq_fintype_card]; exact hqF
    rw [this] at hy
    calc q ^ 5 = q * q ^ 4 := by ring
      _ ≤ _ := hy
  refine h5.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : G σ), rfl⟩

end Kn

end D4Tw

/-- **Orbit bound for `³D₄(q)`.**  Every faithful action of the fixed-point root group
`graphFixedRootGroup TwistTag.D4 K σ` (`|K| = q³`, `σ = (·)^q`) on a finite set has an orbit of size
at least `q⁵`.  Valid in every characteristic. -/
theorem d4tw_orbit_ge {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) {Ω : Type} [Finite Ω]
    [MulAction (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) Ω]
    (hfaith : ∀ g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, q ^ 5 ≤ (MulAction.orbit (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) y).ncard := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hσ' : ∀ c, σ.toRingHom c = c ^ q := hσ
  have hσ3 := D4Tw.sigma_cube σ.toRingHom hK hσ'
  have hne := D4Tw.sigma_ne_id σ.toRingHom hq hK hσ'
  have hF := D4Tw.card_fixedField σ.toRingHom hq hK hσ'
  exact D4Tw.orbit_bound_Kn σ.toRingHom hσ3 hne hF hK
    (fun lam h0 hl => d4tw_torus_scaling σ hq hK hσ lam h0 hl) hfaith


end CFSG.Applications.LeanEval.FiveTransitive
