module

public import LeanEval.Ore.Lie.ReeG2.Gamma
public import LeanEval.Ore.Lie.ReeG2.Arith
public import LeanEval.Ore.Lie.ReeG2.Abstract

/-!
# Main argument for the Ree group `²G₂(3^(2a+1))`

Let `Γ = RG a K` with unipotent radical `Ug` and Borel `Bg = Ug ⋊ T`. Route: (i) torus elements
`tG s` with `s ≠ ±1` act fixed-point-freely on `Ug` (`tG_fpf`), so by the Ellers–Gordeev step of
`ReeG2.Abstract` (`eg_UV`, `lang_conj`) all of `Ug` and the Borel elements are commutators
(`Ug_mem_comm`, `tG_mem_comm`, `borel_mem`); (ii) Bruhat decomposition `g = u t w u'` (`bruhat_decomp`)
plus explicit word identities from `ReeG2.Ident` handle `g ∉ Bg` (`nonBorel_mem`).
-/

public noncomputable section
namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree CFSG.LieType.Chevalley
open CFSG.LeanEval.Ore.ReeEval

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]

instance : CharP K 3 := inferInstanceAs (CharP K ReeTag.G2.prime)

/-- The unipotent radical `U` inside `Γ`. -/
abbrev Ug (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime] : Subgroup (RG a K) :=
  (ReeTag.G2.reeFixedPosUnipotent K a).subgroupOf (ReeTag.G2.reeGamma K a)

/-- The Borel subgroup inside `Γ`. -/
abbrev Bg (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime] : Subgroup (RG a K) :=
  (ReeTag.G2.reeFixedBorel K a).subgroupOf (ReeTag.G2.reeGamma K a)

section Main

variable (hK : Nat.card K = 3 ^ (2 * a + 1)) (ha : 1 ≤ a)
include hK

/-- Root-group elements `uG t b c` lie in the unipotent radical `Ug`. -/
theorem uG_mem_Ug (t b c : K) : uG hK t b c ∈ Ug a K :=
  Subgroup.mem_subgroupOf.2 (coord_mem hK t b c)

/-- The torus normalises `Ug`. -/
theorem tG_conj_mem {s : Kˣ} {u : RG a K} (hu : u ∈ Ug a K) :
    reeTorusΓ hK s * u * (reeTorusΓ hK s)⁻¹ ∈ Ug a K :=
  Subgroup.mem_subgroupOf.2 (reeTorusΓ_conj_mem hK s u (Subgroup.mem_subgroupOf.1 hu))

/-- For `s ≠ ±1`, `T(s)` fixes no nontrivial element of `Ug` under conjugation. -/
theorem tG_fpf {s : Kˣ} (hs1 : s ≠ 1) (hs2 : s ≠ -1) :
    ∀ u ∈ Ug a K, reeTorusΓ hK s * u * (reeTorusΓ hK s)⁻¹ = u → u = 1 := by
  obtain ⟨h1, h2, h3⟩ := pow_ne_one_of hK s hs1 hs2
  intro u hu
  exact torus_fpf_of hK s h1 h2 h3 u (Subgroup.mem_subgroupOf.1 hu)

/-- Lang-type step: for `s ≠ ±1`, every `u * T(s)` with `u ∈ Ug` is conjugate to `T(s)`. -/
theorem lang_conj {s : Kˣ} (hs1 : s ≠ 1) (hs2 : s ≠ -1) {u : RG a K} (hu : u ∈ Ug a K) :
    ∃ x : RG a K, x * reeTorusΓ hK s * x⁻¹ = u * reeTorusΓ hK s := by
  obtain ⟨y, hy, hy'⟩ := exists_inv_mul_conj (reeTorusΓ hK s) (Ug a K)
    (fun u hu => tG_conj_mem hK hu) (tG_fpf hK hs1 hs2) u hu
  refine ⟨y⁻¹, ?_⟩
  calc y⁻¹ * reeTorusΓ hK s * y⁻¹⁻¹ = (y⁻¹ * (reeTorusΓ hK s * y * (reeTorusΓ hK s)⁻¹)) * reeTorusΓ hK s := by
        group
    _ = u * reeTorusΓ hK s := by rw [hy']

include ha in
/-- Ellers–Gordeev step: elements `x * (W u' W)` with `x, u' ∈ Ug` are commutators in `Γ`. -/
theorem eg_UV {x u' : RG a K} (hx : x ∈ Ug a K) (hu : u' ∈ Ug a K) :
    x * (wG hK * u' * wG hK) ∈ commutatorSet (RG a K) := by
  obtain ⟨s, hs⟩ := exists_torus_fixedPointFree ha hK
  refine mem_commutatorSet_UV (Ug a K) (reeTorusΓ hK s) (wG hK)
    (fun u hu => tG_conj_mem hK hu) ?_ (fun u hu => hs u (Subgroup.mem_subgroupOf.1 hu)) ?_
    (wG_sq hK) x u' hx hu
  · intro u hu
    have := tG_conj_mem hK (s := s⁻¹) hu
    rwa [reeTorusΓ_inv hK s, inv_inv] at this
  · rw [wG_tG hK s, reeTorusΓ_inv]

/-- Every torus element `T(s)` is a commutator in `Γ`. -/
theorem tG_mem_comm (s : Kˣ) : reeTorusΓ hK s ∈ commutatorSet (RG a K) := by
  set T := fun r : Kˣ => (reeTorusΓ hK r : RG a K) with hT
  have hWT : ∀ r : Kˣ, wG hK * T r * wG hK = T r⁻¹ := fun r => wG_tG hK r
  have hWW : wG hK * wG hK = 1 := wG_sq hK
  have hWi : (wG hK)⁻¹ = wG hK := wG_inv hK
  have hTm : ∀ r r' : Kˣ, T r * T r' = T (r * r') := fun r r' => tG_mul hK r r'
  have hTi : ∀ r : Kˣ, (T r)⁻¹ = T r⁻¹ := fun r => (reeTorusΓ_inv hK r).symm
  have hTc : ∀ r r' : Kˣ, T r * T r' = T r' * T r := fun r r' => tG_comm hK r r'
  obtain ⟨m, hm⟩ := sq_or_neg_sq hK s
  rcases hm with rfl | rfl
  · refine ⟨T m, wG hK, ?_⟩
    rw [commutatorElement_def, hWi, hTi]
    show T m * wG hK * T m⁻¹ * wG hK = T (m ^ 2)
    have h1 : wG hK * T m⁻¹ * wG hK = T m := by rw [hWT, inv_inv]
    calc T m * wG hK * T m⁻¹ * wG hK = T m * (wG hK * T m⁻¹ * wG hK) := by group
      _ = T (m ^ 2) := by rw [h1, hTm, sq]
  · -- the nonsquare case: `T(-m²) = [T m * c, W]` with `c W c⁻¹ = ι W`
    set c : RG a K := uz hK 0 0 1 * wG hK * (uz hK (-1) (-1) 1)⁻¹ with hc
    have hF : c * wG hK * c⁻¹ = T (-1) * wG hK := by
      have hci : c⁻¹ = uz hK (-1) (-1) 1 * wG hK * (uz hK 0 0 1)⁻¹ := by
        rw [hc, mul_inv_rev, mul_inv_rev, inv_inv, hWi]; group
      rw [hci, hc, ← G_F hK]
      group
    refine ⟨T m * c, wG hK, ?_⟩
    rw [commutatorElement_def, hWi, mul_inv_rev]
    have h1 : wG hK * (T m)⁻¹ * wG hK = T m := by rw [hTi, hWT, inv_inv]
    have e : T (-1 * m ^ 2) = T (-1) * (T m * T m) := by rw [hTm, hTm, sq]
    calc T m * c * wG hK * (c⁻¹ * (T m)⁻¹) * wG hK
        = T m * (c * wG hK * c⁻¹) * (T m)⁻¹ * wG hK := by group
      _ = T m * (T (-1) * wG hK) * (T m)⁻¹ * wG hK := by rw [hF]
      _ = T m * T (-1) * (wG hK * (T m)⁻¹ * wG hK) := by group
      _ = T m * T (-1) * T m := by rw [h1]
      _ = T (-1) * (T m * T m) := by rw [hTc m (-1)]; group
      _ = T (-1 * m ^ 2) := e.symm

include ha in
/-- Every element of the unipotent radical `Ug` is a commutator in `Γ`. -/
theorem Ug_mem_comm {u : RG a K} (hu : u ∈ Ug a K) : u ∈ commutatorSet (RG a K) := by
  have := eg_UV hK ha hu (one_mem (Ug a K))
  rwa [mul_one, wG_sq, mul_one] at this

/-- Elements of the Borel are `u * T(s)`. -/
theorem borel_decomp {g : RG a K} (hg : g ∈ Bg a K) :
    ∃ u ∈ Ug a K, ∃ s : Kˣ, g = u * reeTorusΓ hK s := by
  have hg' : (g : ModGL ReeTag.G2.tag K) ∈ (ReeTag.G2.reeFixedBorel K a : Set (ModGL ReeTag.G2.tag K)) :=
    Subgroup.mem_subgroupOf.1 hg
  rw [ReeTag.reeFixedBorel_eq_mul'] at hg'
  obtain ⟨u0, hu0, t0, ht0, e⟩ := Set.mem_mul.1 hg'
  obtain ⟨s, hs⟩ := ReeTag.exists_smallReeTorusElt_eq ht0
  have hu0Γ : u0 ∈ ReeTag.G2.reeGamma K a := (Subgroup.mem_inf.1 hu0).2
  have e2 : ((reeTorusΓ hK s : RG a K) : ModGL ReeTag.G2.tag K) = t0 := by
    rw [coe_reeTorusΓ]; exact hs
  refine ⟨⟨u0, hu0Γ⟩, Subgroup.mem_subgroupOf.2 hu0, s, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, e2]
  exact e.symm

include ha in
/-- Bruhat decomposition for the rank one group `Γ`: `Γ ∖ B ⊆ B W B`. -/
theorem bruhat_decomp {g : RG a K} (hg : g ∉ Bg a K) :
    ∃ b₁ ∈ Bg a K, ∃ b₂ ∈ Bg a K, g = b₁ * wG hK * b₂ := by
  have hgΓ : (g : ModGL ReeTag.G2.tag K) ∈ (ReeTag.G2.reeGamma K a : Set (ModGL ReeTag.G2.tag K)) :=
    g.2
  rw [ReeTag.reeGamma_eq_iUnion_reeFixedBruhatCell] at hgΓ
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hgΓ
  obtain ⟨b, hb, b', hb', e⟩ := ReeTag.mem_reeFixedBruhatCell.1 hw
  obtain ⟨w₀, hw₀⟩ := exists_longest
  rcases ReeTag.G2_eq_one_or_eq_longest hw₀ w.2 with h1 | h1
  · exfalso
    apply hg
    rw [Subgroup.mem_subgroupOf]
    have : (g : ModGL ReeTag.G2.tag K) = b * b' := by
      rw [← e]
      have hw1 : (w : WeylGroup ReeTag.G2.tag) = 1 := h1
      rw [hw1, canonicalRep_one, mul_one]
    rw [this]
    exact mul_mem hb hb'
  · have hbΓ : b ∈ ReeTag.G2.reeGamma K a := ReeTag.reeFixedBorel_le_reeGamma hb
    have hb'Γ : b' ∈ ReeTag.G2.reeGamma K a := ReeTag.reeFixedBorel_le_reeGamma hb'
    refine ⟨⟨b, hbΓ⟩, Subgroup.mem_subgroupOf.2 hb, ⟨b', hb'Γ⟩, Subgroup.mem_subgroupOf.2 hb', ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← e]
    have hw1 : (w : WeylGroup ReeTag.G2.tag) = w₀ := h1
    rw [hw1, canonicalRep_longest_eq_wordU hw₀]
    rfl

include ha in
theorem nb_helper {e : Kˣ} {d u₁ u₁' u'' : RG a K} (hd : d ∈ Ug a K) (hu₁ : u₁ ∈ Ug a K)
    (hu₁' : u₁' ∈ Ug a K) (hu'' : u'' ∈ Ug a K)
    (hid : wG hK * reeTorusΓ hK e * d = u₁ * (wG hK * u₁' * wG hK)) :
    u'' * wG hK * reeTorusΓ hK e ∈ commutatorSet (RG a K) := by
  refine mem_cs_of_conj d⁻¹ ?_
  have : d⁻¹ * (u'' * wG hK * reeTorusΓ hK e) * d⁻¹⁻¹ = (d⁻¹ * u'' * u₁) * (wG hK * u₁' * wG hK) := by
    rw [inv_inv]
    calc d⁻¹ * (u'' * wG hK * reeTorusΓ hK e) * d = d⁻¹ * u'' * (wG hK * reeTorusΓ hK e * d) := by group
      _ = _ := by rw [hid]; group
  rw [this]
  exact eg_UV hK ha (mul_mem (mul_mem (inv_mem hd) hu'') hu₁) hu₁'

include ha in
theorem nb_one {u'' : RG a K} (hu'' : u'' ∈ Ug a K) :
    u'' * wG hK * reeTorusΓ hK 1 ∈ commutatorSet (RG a K) := by
  refine nb_helper hK ha (d := uz hK 0 0 1) (u₁ := uz hK 1 0 (-1)) (u₁' := uz hK 1 1 0)
    (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _) hu'' ?_
  rw [tG_one, mul_one]
  have := G_N1 hK
  calc wG hK * uz hK 0 0 1 = (wG hK * uz hK 0 0 1 * wG hK) * wG hK := by
        rw [mul_assoc _ (wG hK) (wG hK), wG_sq, mul_one]
    _ = _ := by rw [this]; group

include ha in
theorem nb_neg_one {u'' : RG a K} (hu'' : u'' ∈ Ug a K) :
    u'' * wG hK * reeTorusΓ hK (-1) ∈ commutatorSet (RG a K) := by
  refine nb_helper hK ha (d := uz hK 1 0 0) (u₁ := uz hK 1 (-1) (-1)) (u₁' := uz hK 1 0 0)
    (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _) hu'' ?_
  have := G_N2 hK
  calc wG hK * reeTorusΓ hK (-1) * uz hK 1 0 0
      = (wG hK * reeTorusΓ hK (-1) * uz hK 1 0 0 * wG hK) * wG hK := by
        rw [mul_assoc _ (wG hK) (wG hK), wG_sq, mul_one]
    _ = _ := by rw [this]; group

theorem conj_by_T {u : RG a K} (m r : Kˣ) :
    reeTorusΓ hK m * (u * wG hK * reeTorusΓ hK r) * (reeTorusΓ hK m)⁻¹ =
      (reeTorusΓ hK m * u * (reeTorusΓ hK m)⁻¹) * wG hK * reeTorusΓ hK (m⁻¹ * m⁻¹ * r) := by
  have hTW : reeTorusΓ hK m * wG hK = wG hK * reeTorusΓ hK m⁻¹ := by
    have h := wG_tG hK m⁻¹
    rw [inv_inv] at h
    calc reeTorusΓ hK m * wG hK = (wG hK * reeTorusΓ hK m⁻¹ * wG hK) * wG hK := by rw [h]
      _ = wG hK * reeTorusΓ hK m⁻¹ := by rw [mul_assoc _ (wG hK) (wG hK), wG_sq, mul_one]
  have hc : reeTorusΓ hK m * reeTorusΓ hK r * (reeTorusΓ hK m)⁻¹ = (reeTorusΓ hK r : RG a K) := by
    rw [tG_comm hK m r]; group
  calc reeTorusΓ hK m * (u * wG hK * reeTorusΓ hK r) * (reeTorusΓ hK m)⁻¹
      = (reeTorusΓ hK m * u * (reeTorusΓ hK m)⁻¹) * (reeTorusΓ hK m * wG hK * (reeTorusΓ hK m)⁻¹) *
        (reeTorusΓ hK m * reeTorusΓ hK r * (reeTorusΓ hK m)⁻¹) := by group
    _ = _ := by
      rw [hc, hTW, reeTorusΓ_inv hK m]
      have e : (reeTorusΓ hK m)⁻¹ * (reeTorusΓ hK m)⁻¹ * reeTorusΓ hK r =
          (reeTorusΓ hK (m⁻¹ * m⁻¹ * r) : RG a K) := by
        rw [← reeTorusΓ_inv hK m, tG_mul, tG_mul]
      rw [← e]
      group

include ha in
/-- Every element of `Γ` outside the Borel is a commutator. -/
theorem nonBorel_mem {g : RG a K} (hg : g ∉ Bg a K) : g ∈ commutatorSet (RG a K) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := bruhat_decomp hK ha hg
  refine mem_cs_of_conj (wG hK * b₁⁻¹) ?_
  have e1 : wG hK * b₁⁻¹ * (b₁ * wG hK * b₂) * (wG hK * b₁⁻¹)⁻¹ = (b₂ * b₁) * wG hK := by
    calc wG hK * b₁⁻¹ * (b₁ * wG hK * b₂) * (wG hK * b₁⁻¹)⁻¹
        = (wG hK * wG hK) * b₂ * b₁ * (wG hK)⁻¹ := by group
      _ = (b₂ * b₁) * wG hK := by rw [wG_sq, wG_inv]; group
  rw [e1]
  obtain ⟨u, hu, s, hs⟩ := borel_decomp hK (mul_mem hb₂ hb₁)
  rw [hs]
  have e2 : u * reeTorusΓ hK s * wG hK = u * wG hK * reeTorusΓ hK s⁻¹ := by
    have h := wG_tG hK s⁻¹
    rw [inv_inv] at h
    calc u * reeTorusΓ hK s * wG hK = u * (wG hK * reeTorusΓ hK s⁻¹ * wG hK) * wG hK := by rw [h]
      _ = u * wG hK * reeTorusΓ hK s⁻¹ := by
        calc u * (wG hK * reeTorusΓ hK s⁻¹ * wG hK) * wG hK
            = u * wG hK * reeTorusΓ hK s⁻¹ * (wG hK * wG hK) := by group
          _ = _ := by rw [wG_sq, mul_one]
  rw [e2]
  obtain ⟨m, hm⟩ := sq_or_neg_sq hK s⁻¹
  refine mem_cs_of_conj (reeTorusΓ hK m) ?_
  rw [conj_by_T hK m]
  have hu' := tG_conj_mem hK (s := m) hu
  rcases hm with hm | hm
  · have : m⁻¹ * m⁻¹ * s⁻¹ = 1 := by rw [hm]; group
    rw [this]
    exact nb_one hK ha hu'
  · have : m⁻¹ * m⁻¹ * s⁻¹ = -1 := by rw [hm]; comm_group
    rw [this]
    exact nb_neg_one hK ha hu'

theorem Ug_coord {u : RG a K} (hu : u ∈ Ug a K) : ∃ t b c : K, u = uG hK t b c := by
  have hbij := ReeTag.bijOn_smallReeCoord (a := a) hK
  obtain ⟨⟨t, b, c⟩, -, e⟩ := hbij.2.2 (Subgroup.mem_subgroupOf.1 hu)
  exact ⟨t, b, c, Subtype.ext e.symm⟩

theorem tG_neg_one_sq : reeTorusΓ hK (-1) * reeTorusΓ hK (-1) = (1 : RG a K) := by
  rw [tG_mul]; norm_num [tG_one]

theorem iota_uG (t b c : K) :
    reeTorusΓ hK (-1) * uG hK t b c * (reeTorusΓ hK (-1))⁻¹ = uG hK (-t) b (-c) := by
  rw [tG_uG hK]
  have hodd : Odd (3 ^ a) := Odd.pow (by decide)
  have e1 : (((-1 : Kˣ) ^ (2 * 3 ^ a - 1) : Kˣ) : K) = -1 := by
    have : Odd (2 * 3 ^ a - 1) := by
      obtain ⟨k, hk⟩ := hodd; exact ⟨2 * k, by omega⟩
    rw [Odd.neg_one_pow this]; simp
  have e2 : (((-1 : Kˣ) ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) = 1 := by
    have : Even (1 - (3 ^ a : ℤ)) := by
      obtain ⟨k, hk⟩ := hodd
      have hk' : (3 : ℤ) ^ a = 2 * k + 1 := by exact_mod_cast hk
      exact ⟨-k, by omega⟩
    rw [Even.neg_one_zpow this]; simp
  have e3 : (((-1 : Kˣ) : K)) ^ 3 ^ a = -1 := by
    simp only [Units.val_neg, Units.val_one]; exact Odd.neg_one_pow hodd
  rw [e1, e2, e3]
  congr 1 <;> ring

theorem tG_E (s : Kˣ) (b : K) :
    reeTorusΓ hK s * uG hK 0 b 0 * (reeTorusΓ hK s)⁻¹ =
      uG hK 0 (((s ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b) 0 := by
  rw [tG_uG hK]
  congr 1 <;> ring

theorem iota_mul_uG (t b c : K) :
    reeTorusΓ hK (-1) * uG hK t b c = uG hK (-t) b (-c) * reeTorusΓ hK (-1) := by
  have h := iota_uG hK t b c
  rwa [mul_inv_eq_iff_eq_mul] at h

theorem sigma_neg' (t : K) : smallReeSigma a (-t) = - smallReeSigma a t := by
  unfold smallReeSigma
  exact Odd.neg_pow (Odd.mul (by decide) (Odd.pow (by decide))) t

theorem smallSigma_zero' : smallReeSigma a (0 : K) = 0 := smallReeSigma_zero

theorem iota_reduce (t b c : K) :
    ∃ x : RG a K, x * (reeTorusΓ hK (-1) * uG hK t b c) * x⁻¹ =
      reeTorusΓ hK (-1) * uG hK 0 (b + smallReeSigma a t * t) 0 := by
  refine ⟨uG hK (-t) 0 (b * t - c), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  have h3 : (3 : K) = 0 := three_eq_zero
  have hL : uG hK (-t) 0 (b * t - c) * (reeTorusΓ hK (-1) * uG hK t b c) =
      (uG hK (-t) 0 (b * t - c) * uG hK (-t) b (-c)) * reeTorusΓ hK (-1) := by
    rw [iota_mul_uG hK t b c, mul_assoc]
  have hR : reeTorusΓ hK (-1) * uG hK 0 (b + smallReeSigma a t * t) 0 * uG hK (-t) 0 (b * t - c) =
      (uG hK (-0) (b + smallReeSigma a t * t) (-0) * uG hK (-(-t)) 0 (-(b * t - c))) *
        reeTorusΓ hK (-1) := by
    rw [iota_mul_uG hK 0 (b + smallReeSigma a t * t) 0, mul_assoc,
      iota_mul_uG hK (-t) 0 (b * t - c), ← mul_assoc]
  have e1 : uG hK (-t) 0 (b * t - c) * uG hK (-t) b (-c) =
      uG hK (-0) (b + smallReeSigma a t * t) (-0) * uG hK (-(-t)) 0 (-(b * t - c)) := by
    rw [uG_mul hK, uG_mul hK, sigma_neg' hK, neg_zero, smallSigma_zero' hK]
    congr 1
    · linear_combination (-t) * h3
    · ring
    · linear_combination (b * t - c) * h3
  rw [hL, hR, e1]

theorem uz_eq (t b c : ℤ) : uz hK t b c = uG hK (t : K) (b : K) (c : K) := rfl

include ha in
theorem iotaE_pos : reeTorusΓ hK (-1) * uG hK 0 1 0 ∈ commutatorSet (RG a K) := by
  refine mem_cs_of_conj (uz hK 0 0 1 * wG hK) ?_
  have e : uz hK 0 0 1 * wG hK * (reeTorusΓ hK (-1) * uG hK 0 1 0) * (uz hK 0 0 1 * wG hK)⁻¹ =
      uz hK 0 0 1 * wG hK * reeTorusΓ hK (-1) * uz hK 0 1 0 * wG hK * (uz hK 0 0 1)⁻¹ := by
    rw [mul_inv_rev, wG_inv, uz_eq hK 0 1 0]
    simp only [Int.cast_zero, Int.cast_one]
    group
  rw [e, G_Bp hK]
  exact eg_UV hK ha (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _)

include ha in
theorem iotaE_neg : reeTorusΓ hK (-1) * uG hK 0 (-1) 0 ∈ commutatorSet (RG a K) := by
  refine mem_cs_of_conj (uz hK 0 0 1 * wG hK) ?_
  have e : uz hK 0 0 1 * wG hK * (reeTorusΓ hK (-1) * uG hK 0 (-1) 0) * (uz hK 0 0 1 * wG hK)⁻¹ =
      uz hK 0 0 1 * wG hK * reeTorusΓ hK (-1) * uz hK 0 (-1) 0 * wG hK * (uz hK 0 0 1)⁻¹ := by
    rw [mul_inv_rev, wG_inv, uz_eq hK 0 (-1) 0]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg]
    group
  rw [e, G_Bm hK]
  exact eg_UV hK ha (uG_mem_Ug hK _ _ _) (uG_mem_Ug hK _ _ _)

include ha in
theorem iotaE_mem (b : K) : reeTorusΓ hK (-1) * uG hK 0 b 0 ∈ commutatorSet (RG a K) := by
  by_cases hb : b = 0
  · subst hb
    rw [uG_zero hK, mul_one]
    exact tG_mem_comm hK (-1)
  · obtain ⟨m, hm⟩ := sq_or_neg_sq hK (Units.mk0 b hb)
    obtain ⟨s, hs⟩ := sq_mem_range_phi hK m⁻¹
    have hconj : reeTorusΓ hK s * (reeTorusΓ hK (-1) * uG hK 0 b 0) * (reeTorusΓ hK s)⁻¹ =
        reeTorusΓ hK (-1) * uG hK 0 (((s ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b) 0 := by
      rw [← tG_E hK s b]
      calc reeTorusΓ hK s * (reeTorusΓ hK (-1) * uG hK 0 b 0) * (reeTorusΓ hK s)⁻¹
          = (reeTorusΓ hK s * reeTorusΓ hK (-1)) * uG hK 0 b 0 * (reeTorusΓ hK s)⁻¹ := by group
        _ = (reeTorusΓ hK (-1) * reeTorusΓ hK s) * uG hK 0 b 0 * (reeTorusΓ hK s)⁻¹ := by
            rw [tG_comm hK s (-1)]
        _ = _ := by group
    refine mem_cs_of_conj (reeTorusΓ hK s) ?_
    rw [hconj, hs]
    rcases hm with hm | hm
    · have : (((m⁻¹ ^ 2 : Kˣ) : K)) * b = 1 := by
        have := congrArg Units.val hm
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at this ⊢
        rw [this]; field_simp [m.ne_zero]
      rw [this]; exact iotaE_pos hK ha
    · have : (((m⁻¹ ^ 2 : Kˣ) : K)) * b = -1 := by
        have := congrArg Units.val hm
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          Units.val_mul, Units.val_neg, Units.val_one] at this ⊢
        rw [this]; field_simp [m.ne_zero]
      rw [this]; exact iotaE_neg hK ha

include ha in
/-- Every element of the Borel subgroup is a commutator. -/
theorem borel_mem {g : RG a K} (hg : g ∈ Bg a K) : g ∈ commutatorSet (RG a K) := by
  obtain ⟨u, hu, s, rfl⟩ := borel_decomp hK hg
  by_cases hs1 : s = 1
  · subst hs1
    rw [tG_one, mul_one]
    exact Ug_mem_comm hK ha hu
  by_cases hs2 : s = -1
  · subst hs2
    obtain ⟨t, b, c, rfl⟩ := Ug_coord hK hu
    have e : uG hK t b c * reeTorusΓ hK (-1) = reeTorusΓ hK (-1) * uG hK (-t) b (-c) := by
      have := iota_mul_uG hK (-t) b (-c)
      rw [neg_neg, neg_neg] at this
      exact this.symm
    rw [e]
    obtain ⟨x, hx⟩ := iota_reduce hK (-t) b (-c)
    refine mem_cs_of_conj x ?_
    rw [hx]
    exact iotaE_mem hK ha _
  · obtain ⟨x, hx⟩ := lang_conj hK hs1 hs2 hu
    rw [← hx]
    exact conj_mem_cs (tG_mem_comm hK s) x

end Main
