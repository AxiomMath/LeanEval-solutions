module

public import LeanEval.Ore.Lie.TwistedE6.G.Z0Torus
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusPow
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusLayer2

/-!
# ²E₆(4), node 0: layer fixed-point-freeness of the central torus (port of RoutePTorusLayer*/Pow)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the F4 node-1 level -/
@[expose] def levelW0 (k : Type) [Field k] (θ : k →+* k) :
    (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : Fin (twistedDatum k θ).rank => ℤ) (nf 0)

theorem levelW00_apply (β : Fin (twistedDatum k θ).rank → ℤ) : levelW0 k θ β = β (nf 0) := rfl

/-- signed level `s • levelW0` -/
@[expose] def levelWs0 (k : Type) [Field k] (θ : k →+* k) (s : ℤ) :
    (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ := s • levelW0 k θ


theorem mu_zpow_ne_one0 {μ : kˣ} (hμ : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → μ ^ l ≠ 1) {n : ℤ} (hn : n ≠ 0)
    (h2 : |n| ≤ 2) : μ ^ n ≠ 1 := by
  intro h
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h' : μ ^ (-n) = 1 := by rw [zpow_neg, h, inv_one]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← hm, zpow_natCast] at h'
    exact hμ m (by omega) (by rw [abs_le] at h2; omega) h'
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← hm, zpow_natCast] at h
    exact hμ m (by omega) (by rw [abs_le] at h2; omega) h


section Surj

variable (hθ : ∀ c, θ (θ c) = c) {μ : kˣ} (hμ : Units.map (θ : k →* k) μ = μ)
  (hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → μ ^ l ≠ 1)

include hμo in
/-- surjectivity of `y ↦ [z, y]` on `X_β` when `μ^{w β} ≠ 1`. -/
theorem levelTorus_surj0 {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList0 μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (hlev : β (nf 0) ≠ 0)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    ∃ y ∈ twistedRootGroup k θ β, z * y * z⁻¹ * y⁻¹ = x := by
  classical
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  set X := twistedRootGroup k θ β with hX
  have hcommX : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := by
    obtain ⟨α, hα, hp⟩ := exists_proj_eq hβ
    intro a ha b hb
    exact (commute_of_mem_sup_rootGroup_rho hα ((mem_twistedRootGroup_iff θ hα hp a).1 ha)
      ((mem_twistedRootGroup_iff θ hα hp b).1 hb)).eq |> fun h => Subtype.ext (by simpa using h)
  let f : X → X := fun y => ⟨z * y * z⁻¹ * (y : fixedGroup k θ)⁻¹,
    X.mul_mem (hn β hβ y y.2) (X.inv_mem y.2)⟩
  have hf : ∀ a b : X, f (a * b) = f a * f b := by
    intro a b
    apply Subtype.ext
    have hB : (z * (b : fixedGroup k θ) * z⁻¹ * (b : fixedGroup k θ)⁻¹) ∈ X :=
      X.mul_mem (hn β hβ b b.2) (X.inv_mem b.2)
    have hc := hcommX _ hB _ (X.inv_mem a.2)
    change z * ((a : fixedGroup k θ) * b) * z⁻¹ * ((a : fixedGroup k θ) * b)⁻¹ =
      (z * a * z⁻¹ * (a : fixedGroup k θ)⁻¹) * (z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹)
    calc z * ((a : fixedGroup k θ) * b) * z⁻¹ * ((a : fixedGroup k θ) * b)⁻¹
        = (z * a * z⁻¹) * ((z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹) * (a : fixedGroup k θ)⁻¹) := by group
      _ = (z * a * z⁻¹) * ((a : fixedGroup k θ)⁻¹ * (z * b * z⁻¹ * (b : fixedGroup k θ)⁻¹)) := by
          rw [hc]
      _ = _ := by group
  let F : X →* X := MonoidHom.mk' f hf
  have hchar : ∀ α ∈ fibreList β, HLchar (levList0 μ) α ≠ 1 := by
    intro α hα
    rw [HLchar_levList0 μ (mem_fibreList hβ hα).1, level_fibre0 hβ hα]
    exact mu_zpow_ne_one0 hμo hlev (level_abs_le0 hβ)
  have hη : ∃ η : ℤ, 0 < η * ht β := by
    have h0 : ht β ≠ 0 := by
      have key : ∀ β ∈ rootFinset Tag.F4, ht β ≠ 0 := by decide +kernel
      exact key β (mem_rootFinset.2 hβ)
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  obtain ⟨η, hη⟩ := hη
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 fun y hy => ?_
    have h1 : z * (y : fixedGroup k θ) * z⁻¹ * (y : fixedGroup k θ)⁻¹ = 1 :=
      congrArg Subtype.val hy
    have h2 : z * (y : fixedGroup k θ) = (y : fixedGroup k θ) * z := by
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)
    exact Subtype.ext (root_fixed_trivial z hz hβ hchar hη y.2 h2)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

end Surj


theorem levelWs00_apply (s : ℤ) (β : Fin (twistedDatum k θ).rank → ℤ) :
    levelWs0 k θ s β = s * β (nf 0) := rfl


variable {μ : kˣ} (hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → μ ^ l ≠ 1)

include hμo in
/-- **hsurj** in the exact form: every `x ∈ X_β` is `[z, y]` with `y ∈ X_β`. -/
theorem z_hsurj0 {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList0 μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    (s : ℤ) (l : ℤ) (hl : 1 ≤ l)
    (α : Fin (twistedDatum k θ).rank → ℤ) (hα : α ∈ (twistedDatum k θ).roots)
    (hw : levelWs0 k θ s α = l) {x : fixedGroup k θ} (hx : x ∈ (twistedDatum k θ).rootGroup α) :
    ∃ y ∈ (twistedDatum k θ).rootGroup α, (z * y * z⁻¹ * y⁻¹)⁻¹ * x = 1 := by
  have hroot := isRoot_of_mem_twistedDatum_roots θ hα
  have hlev : α (nf 0) ≠ 0 := by
    intro h0
    rw [levelWs00_apply, h0, mul_zero] at hw
    omega
  obtain ⟨y, hy, hyx⟩ := levelTorus_surj0 hμo hz hn hroot hlev hx
  exact ⟨y, hy, by rw [hyx, inv_mul_cancel]⟩

include hμo in
/-- **`z_layer_fpf0`** -/
theorem z_layer_fpf0 {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList0 μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    (s : ℤ) (l : ℤ) (hl : 1 ≤ l) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) l,
      z * y * z⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  have habel : ∀ β ∈ (twistedDatum k θ).roots, ∀ x ∈ (twistedDatum k θ).rootGroup β,
      ∀ y ∈ (twistedDatum k θ).rootGroup β, x * y = y * x := fun β hβ x hx y hy =>
    twistedRootGroup_comm (isRoot_of_mem_twistedDatum_roots θ hβ) hx hy
  have hpar := Datum.hpar_of_reduced (twistedDatum k θ) (levelWs0 k θ s) rfl habel
  have hcomm := Datum.datum_comm (twistedDatum k θ) (levelWs0 k θ s)
    (commutator_mem_twistedDatum (k := k) (θ := θ)) hpar
  refine Datum.datum_layer (twistedDatum k θ) (levelWs0 k θ s) hcomm l hl z
    (fun α hα _ x hx => hn α (isRoot_of_mem_twistedDatum_roots θ hα) x hx)
    (fun α hα hw x hx => ?_)
  obtain ⟨y, hy, h1⟩ := z_hsurj0 hμo hz hn s l hl α hα hw hx
  exact ⟨y, hy, by rw [h1]; exact one_mem _⟩


theorem levList0_pow (μ : kˣ) (n : ℕ) :
    (levList0 μ).map (fun p => (p.1, p.2 ^ n)) = levList0 (μ ^ n) := by
  have pz : ∀ c : ℤ, (μ ^ c) ^ n = (μ ^ n) ^ c := fun c => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [levList0, List.map_cons, List.map_nil, pz]


variable (hθ : ∀ c, θ (θ c) = c) (hμ : Units.map (θ : k →* k) μ = μ)

include hθ hμ hμo in
/-- **`zb_layer_fpf0`.** -/
theorem zb_layer_fpf0 {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList0 μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    {b : fixedGroup k θ} (hzb : z * b = b * z) {P : ℕ} (hbP : b ^ P = 1)
    (hcop : Nat.Coprime (orderOf μ) P) (s : ℤ) (l : ℤ) (hl : 1 ≤ l)
    (hbN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1),
      b * n * b⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1)) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) l,
      (z * b) * y * (z * b)⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) := by
  intro y hy hcomm
  have hμP : Units.map (θ : k →* k) (μ ^ P) = μ ^ P := by rw [map_pow, hμ]
  have hμoP : ∀ l' : ℕ, 1 ≤ l' → l' ≤ 2 → (μ ^ P) ^ l' ≠ 1 := by
    intro l' h1 h2 h
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at h
    have := (Nat.Coprime.dvd_of_dvd_mul_left hcop h)
    exact hμo l' h1 h2 (orderOf_dvd_iff_pow_eq_one.1 this)
  obtain ⟨z', hz', -, hz'x, hz'n⟩ := exists_central0 hθ (μ ^ P) hμP
  have hzP : z' = z ^ P := by
    apply Subtype.ext
    rw [hz', Subgroup.coe_pow, hz, HL_pow, levList0_pow]
  have hzbP : (z * b) ^ P = z' := by rw [mul_pow_of_pow_eq_one hzb hbP, hzP]
  -- `z * b` normalises the filtration
  have hzN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1),
      z * n * z⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) := by
    have hle : Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) ≤
        (Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1)).comap (MulAut.conj z).toMonoidHom :=
      iSup₂_le fun β hβ x hx => Subgroup.mem_comap.2
        (Layer.mem_Fil _ _ _ hβ.1 hβ.2 (hn β (isRoot_of_mem_twistedDatum_roots θ hβ.1) x hx))
    exact fun n hn' => hle hn'
  have hgN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1),
      (z * b) * n * (z * b)⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) (l + 1) := by
    intro n hn'
    have e : (z * b) * n * (z * b)⁻¹ = z * (b * n * b⁻¹) * z⁻¹ := by group
    rw [e]
    exact hzN _ (hbN n hn')
  have hP := pow_comm_mem hgN hcomm P
  rw [hzbP] at hP
  exact z_layer_fpf0 hμoP hz' hz'n s l hl y hy hP


end CFSG.LeanEval.Ore.TwistedE6G
