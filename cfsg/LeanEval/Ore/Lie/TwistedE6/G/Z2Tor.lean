module

public import LeanEval.Ore.Lie.TwistedE6.G.Z0Tor

/-!
# ²E₆(2): the centre of `fixedGroup k θ` and the torus split `Tor = Z · (Tor ∩ G1)` (item T2-Z)

At `|k| = 4`, `θ = Frob₂`: `k^× = ⟨g⟩` has order 3, `hHat 0 = hHat 1 = 1`, `hHat 2 ≅ hHat 3 ≅ C₃`, and
`z₀ = P₃(g) · P₂(g²)` (exponent vector `(1,0,2,0,1,2)`) is central.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the parameter list of the central element (exponent vector `(1,0,2,0,1,2)`) -/
@[expose] def cenList (g : kˣ) : List (Fin (Tag.rank .E6) × kˣ) :=
  [(nd 0, g), (nd 5, g ^ (2 : ℤ)), (nd 2, g ^ (2 : ℤ)), (nd 4, g)]

/-- the weight sum is `0 mod 3` on every `E₆` root -/
theorem cen_weight_mod : ∀ γ ∈ rootFinset Tag.E6,
    (MinData.toWeight γ (nd 0) + 2 * MinData.toWeight γ (nd 5) + 2 * MinData.toWeight γ (nd 2)
      + MinData.toWeight γ (nd 4)) % 3 = 0 := by
  decide +kernel

theorem HLchar_cenList (g : kˣ) (hg : g ^ 3 = 1) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    HLchar (cenList g) γ = 1 := by
  have hm := cen_weight_mod γ (mem_rootFinset.2 hγ)
  have e : HLchar (cenList g) γ = g ^ (MinData.toWeight γ (nd 0) + 2 * MinData.toWeight γ (nd 5)
      + 2 * MinData.toWeight γ (nd 2) + MinData.toWeight γ (nd 4)) := by
    simp only [HLchar, cenList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  rw [e]
  obtain ⟨m, hm'⟩ := Int.dvd_of_emod_eq_zero hm
  rw [hm', zpow_mul]
  have : g ^ (3 : ℤ) = 1 := by simpa using hg
  rw [this, one_zpow]

/-- `z` commuting with every `E₆` root group commutes with every twisted root group. -/
theorem z_comm_all {z : fixedGroup k θ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α c)
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) : z * x = x * z := by
  obtain ⟨φ, hφ, hyeq⟩ := exists_decomp_fibreList θ hβ hx
  have hc : ∀ α ∈ fibreList β, (z : e6Data_valid.minGroup k) * φ α *
      (z : e6Data_valid.minGroup k)⁻¹ = φ α := by
    intro α hα
    obtain ⟨c, hcα⟩ := (e6Data_valid.mem_rootGroup k).1 (hφ α hα)
    rw [← hcα, hzx α (mem_fibreList hβ hα).1 c]
  have hprod : (z : e6Data_valid.minGroup k) * (x : e6Data_valid.minGroup k) *
      (z : e6Data_valid.minGroup k)⁻¹ = (x : e6Data_valid.minGroup k) := by
    have := map_list_prod (MulAut.conj (z : e6Data_valid.minGroup k)).toMonoidHom
      ((fibreList β).map φ)
    rw [hyeq]
    have e2 : ((fibreList β).map (fun α => (z : e6Data_valid.minGroup k) * φ α *
        (z : e6Data_valid.minGroup k)⁻¹)).prod = ((fibreList β).map φ).prod :=
      congrArg List.prod (List.map_congr_left hc)
    simpa [List.map_map, Function.comp_def, e2] using this
  have : (z : e6Data_valid.minGroup k) * x = x * (z : e6Data_valid.minGroup k) := by
    have := congrArg (fun w => w * (z : e6Data_valid.minGroup k)) hprod
    simpa [mul_assoc] using this
  exact Subtype.ext this

include hθ in
theorem center_of_forall_root {z : fixedGroup k θ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α c) :
    z ∈ Subgroup.center (fixedGroup k θ) := by
  rw [Subgroup.mem_center_iff]
  intro w
  have htop : (⊤ : Subgroup (fixedGroup k θ)) ≤ Subgroup.centralizer ({z} : Set (fixedGroup k θ)) := by
    rw [← iSup_twistedDatum_rootGroup θ hθ]
    refine iSup₂_le fun β hβ x hx => ?_
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
    exact z_comm_all hzx ((mem_roots_iff k θ).1 hβ) hx
  exact (Subgroup.mem_centralizer_iff.1 (htop (Subgroup.mem_top w)) z rfl).symm

/-- the monoid hom `u ↦ tt j u` -/
@[expose] def ttHom (j : Fin (Tag.rank .F4)) : (Apar θ j)ˣ →* fixedGroup k θ :=
  MonoidHom.mk' (tt hθ j) (tt_mul hθ j)

/-- at `q = 2`, `hHat` of the long nodes is trivial -/
theorem hHat_fixed_trivial (hFr : ∀ c, θ c = c ^ 2) (i : Fin (Tag.rank .F4))
    (hi : i = nf 0 ∨ i = nf 1) {x : fixedGroup k θ} (hx : x ∈ hHat k θ i) : x = 1 := by
  have hone : ∀ t : fixedUnits θ, (t : kˣ) = 1 := by
    intro t
    have h1 := (mem_fixedUnits θ).1 t.2
    have h2 := h1
    rw [hFr] at h2
    apply Units.ext
    have hne : ((t : kˣ) : k) ≠ 0 := (t : kˣ).ne_zero
    have : ((t : kˣ) : k) * (((t : kˣ) : k) - 1) = 0 := by
      calc ((t : kˣ) : k) * (((t : kˣ) : k) - 1) = ((t : kˣ) : k) ^ 2 - ((t : kˣ) : k) := by ring
        _ = 0 := by rw [h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · simpa [sub_eq_zero] using h
  rw [hHat, Subgroup.mem_subgroupOf] at hx
  rcases hi with rfl | rfl
  · obtain ⟨t, ht⟩ := hx
    apply Subtype.ext
    rw [← ht]
    change e6Data_valid.hm k (nd 1) (t : kˣ) = 1
    rw [hone t, e6Data_valid.hm_one]
  · obtain ⟨t, ht⟩ := hx
    apply Subtype.ext
    rw [← ht]
    change e6Data_valid.hm k (nd 3) (t : kˣ) = 1
    rw [hone t, e6Data_valid.hm_one]

theorem hHat2_eq {x : fixedGroup k θ} (hx : x ∈ hHat k θ (nf 2)) :
    ∃ u : kˣ, x = tt hθ ⟨1, by decide⟩ (ofK1 u) := by
  rw [hHat, Subgroup.mem_subgroupOf] at hx
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, Subtype.ext (by rw [tt1_val hθ]; exact hu.symm)⟩

theorem hHat3_eq {x : fixedGroup k θ} (hx : x ∈ hHat k θ (nf 3)) :
    ∃ u : kˣ, x = tt hθ ⟨0, by decide⟩ (ofK0 u) := by
  rw [hHat, Subgroup.mem_subgroupOf] at hx
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, Subtype.ext (by rw [tt0_val hθ]; exact hu.symm)⟩

/-- `tt` of the two short nodes, as functions of `kˣ` -/
@[expose] def T0 (y : kˣ) : fixedGroup k θ := tt hθ ⟨0, by decide⟩ (ofK0 y)
@[expose] def T1 (x : kˣ) : fixedGroup k θ := tt hθ ⟨1, by decide⟩ (ofK1 x)

theorem T0_mul (y y' : kˣ) : T0 hθ (y * y') = T0 hθ y * T0 hθ y' :=
  tt_mul hθ ⟨0, by decide⟩ (ofK0 y) (ofK0 y')

theorem T1_mul (x x' : kˣ) : T1 hθ (x * x') = T1 hθ x * T1 hθ x' :=
  tt_mul hθ ⟨1, by decide⟩ (ofK1 x) (ofK1 x')

theorem T0_zpow (y : kˣ) (n : ℤ) : T0 hθ (y ^ n) = T0 hθ y ^ n :=
  (MonoidHom.mk' (T0 hθ) (T0_mul hθ)).map_zpow y n

theorem T1_zpow (x : kˣ) (n : ℤ) : T1 hθ (x ^ n) = T1 hθ x ^ n :=
  (MonoidHom.mk' (T1 hθ) (T1_mul hθ)).map_zpow x n

theorem T0_mem (y : kˣ) : T0 hθ y ∈ hHat k θ (nf 3) := tt_mem_hHat hθ ⟨0, by decide⟩ (ofK0 y)
theorem T1_mem (x : kˣ) : T1 hθ x ∈ hHat k θ (nf 2) := tt_mem_hHat hθ ⟨1, by decide⟩ (ofK1 x)

/-- the semisimple Levi part used for `²E₆(2)` (remove node 3) -/
@[expose] def G1two (k : Type) [Field k] (θ : k →+* k) : Subgroup (fixedGroup k θ) :=
  G1N k θ (nf 3) ⊔ hHat k θ (nf 2)

include hθ in
/-- **T2-Z.** At `|k| = 4`: the torus is `Z · (Tor ∩ G1)`. -/
theorem t2_centre_split (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) :
    ∀ t ∈ ⨆ j, hHat k θ j, ∃ z ∈ Subgroup.center (fixedGroup k θ),
      ∃ D ∈ G1two k θ ⊓ ⨆ j, hHat k θ j, t = z * D := by
  obtain ⟨g, hg⟩ := exists_generator_ord (q := 2) hk
  have hg3 : g ^ 3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hg]; norm_num
  have hθg : Units.map (θ : k →* k) g = g ^ (2 : ℤ) := by
    apply Units.ext; simp [hFr]
  have hg4 : g ^ (4 : ℤ) = g := by
    have h3' : g ^ (3 : ℤ) = 1 := by simpa using hg3
    calc g ^ (4 : ℤ) = g ^ ((3 : ℤ) + 1) := by norm_num
      _ = g ^ (3 : ℤ) * g := zpow_add_one g 3
      _ = g := by rw [h3', one_mul]
  have hθg2 : Units.map (θ : k →* k) (g ^ (2 : ℤ)) = g := by
    rw [map_zpow, hθg, ← zpow_mul]; simpa using hg4
  -- the central element
  set z0 : fixedGroup k θ := T0 hθ g * T1 hθ (g ^ (2 : ℤ)) with hz0
  have hz0val : (z0 : e6Data_valid.minGroup k) = HL (cenList g) := by
    rw [hz0]
    unfold T0 T1
    rw [Subgroup.coe_mul, tt0_val hθ, tt1_val hθ, hθg, hθg2]
    simp only [HL, cenList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc]
  have hcen : z0 ∈ Subgroup.center (fixedGroup k θ) :=
    center_of_forall_root hθ (fun α hα c => by
      rw [hz0val, HL_conj hα, HLchar_cenList g hg3 hα]; simp)
  -- every unit is a power of `g`
  have hzp : ∀ w : kˣ, ∃ m : ℤ, g ^ m = w := by
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, Nat.card_units, hk]
    intro w
    have : w ∈ Subgroup.zpowers g := by rw [htop]; exact Subgroup.mem_top w
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨m, hm⟩
  -- `⨆ hHat = hHat 2 ⊔ hHat 3`
  have hsup : (⨆ j, hHat k θ j) ≤ hHat k θ (nf 2) ⊔ hHat k θ (nf 3) := by
    refine iSup_le fun i => ?_
    match i with
    | ⟨0, _⟩ =>
      intro x hx
      rw [hHat_fixed_trivial hFr (nf 0) (Or.inl rfl) hx]; exact one_mem _
    | ⟨1, _⟩ =>
      intro x hx
      rw [hHat_fixed_trivial hFr (nf 1) (Or.inr rfl) hx]; exact one_mem _
    | ⟨2, _⟩ => exact le_sup_left
    | ⟨3, _⟩ => exact le_sup_right
  have hnorm : hHat k θ (nf 2) ≤ Subgroup.normalizer (hHat k θ (nf 3) : Set (fixedGroup k θ)) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro h
    have hc : ∀ h' ∈ hHat k θ (nf 3), a * h' * a⁻¹ = h' := fun h' hh' => by
      rw [(hHat_commute θ hθ ha hh').eq]; group
    constructor
    · intro hh; rw [hc h hh]; exact hh
    · intro hh
      have hcm : a * (a * h * a⁻¹) = (a * h * a⁻¹) * a := (hHat_commute θ hθ ha hh).eq
      have : a * h * a⁻¹ = h := by
        have h2 : a⁻¹ * (a * h * a⁻¹) * a = a * h * a⁻¹ := by
          calc a⁻¹ * (a * h * a⁻¹) * a = a⁻¹ * ((a * h * a⁻¹) * a) := mul_assoc _ _ _
            _ = a⁻¹ * (a * (a * h * a⁻¹)) := by rw [← hcm]
            _ = a * h * a⁻¹ := inv_mul_cancel_left _ _
        have h3 : a⁻¹ * (a * h * a⁻¹) * a = h := by group
        rw [← h2, h3]
      rw [this] at hh
      exact hh
  intro t ht
  have hts := hsup ht
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm, Set.mem_mul] at hts
  obtain ⟨a, ha, b, hb, rfl⟩ := hts
  obtain ⟨u, rfl⟩ := hHat2_eq hθ ha
  obtain ⟨v, rfl⟩ := hHat3_eq hθ hb
  obtain ⟨m, rfl⟩ := hzp u
  obtain ⟨n, rfl⟩ := hzp v
  refine ⟨z0 ^ n, zpow_mem hcen n, T1 hθ (g ^ (m - 2 * n)),
    ⟨Subgroup.mem_sup_right (T1_mem hθ _), Subgroup.mem_iSup_of_mem _ (T1_mem hθ _)⟩, ?_⟩
  have c01 : Commute (T0 hθ g) (T1 hθ (g ^ (2 : ℤ))) :=
    hHat_commute θ hθ (T0_mem hθ g) (T1_mem hθ _)
  have c10 : T1 hθ (g ^ m) * T0 hθ (g ^ n) = T0 hθ (g ^ n) * T1 hθ (g ^ m) :=
    (hHat_commute θ hθ (T1_mem hθ _) (T0_mem hθ _)).eq
  have hexp : (g ^ (2 : ℤ)) ^ n * g ^ (m - 2 * n) = g ^ m := by
    rw [← zpow_mul, ← zpow_add]; congr 1; ring
  show T1 hθ (g ^ m) * T0 hθ (g ^ n) = z0 ^ n * T1 hθ (g ^ (m - 2 * n))
  rw [hz0, c01.mul_zpow, mul_assoc, ← T0_zpow, ← T1_zpow, ← T1_mul, hexp, c10]

end CFSG.LeanEval.Ore.TwistedE6Core
