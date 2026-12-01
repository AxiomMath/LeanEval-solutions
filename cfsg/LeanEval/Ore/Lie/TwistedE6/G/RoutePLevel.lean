module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusPow
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDecomp

/-!
# ²E₆(5), route P (iii/iv): the level torus is central in the Levi and `z b` is fpf on the layers
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TrialityD4Core CFSG.LeanEval.Ore.TwistedE6G
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem HL_mem_torus : ∀ l : List (Fin (Tag.rank .E6) × kˣ),
    (HL l : e6Data_valid.minGroup k) ∈ ⨆ i, e6Data_valid.torus k i
  | [] => by simp [HL]
  | p :: l => by
    have e : HL (p :: l) = e6Data_valid.hm k p.1 p.2 * HL l := by simp [HL]
    rw [e]
    exact mul_mem (Subgroup.mem_iSup_of_mem p.1 (e6Data_valid.hm_mem_torus k p.1 p.2)) (HL_mem_torus l)

theorem commute_torus {x y : e6Data_valid.minGroup k} (hx : x ∈ ⨆ i, e6Data_valid.torus k i)
    (hy : y ∈ ⨆ i, e6Data_valid.torus k i) : x * y = y * x := by
  obtain ⟨μ, hμ⟩ := e6Data_valid.exists_diagOp_of_mem_iSup_torus k hx
  obtain ⟨ν, hν⟩ := e6Data_valid.exists_diagOp_of_mem_iSup_torus k hy
  exact e6Data_valid.endo_injective k (by
    rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, hμ, hν, diagOp_comm])

theorem hHat_le_torus :
    (⨆ i, hHat k θ i) ≤ (⨆ a, e6Data_valid.torus k a).comap (fixedGroup k θ).subtype :=
  iSup_le fun i x hx => by
    rw [hHat, Subgroup.mem_subgroupOf] at hx
    exact hHatE_le_iSup_torus θ i hx

/-- `z` (value `HL (levList μ)`) commutes with the whole torus `⨆ hHat`. -/
theorem z_comm_hHat {z : fixedGroup k θ} {μ : kˣ}
    (hz : (z : e6Data_valid.minGroup k) = HL (levList μ)) {h : fixedGroup k θ}
    (hh : h ∈ ⨆ i, hHat k θ i) : z * h = h * z := by
  have h1 : (h : e6Data_valid.minGroup k) ∈ ⨆ a, e6Data_valid.torus k a := hHat_le_torus hh
  have h2 : (z : e6Data_valid.minGroup k) ∈ ⨆ a, e6Data_valid.torus k a := hz ▸ HL_mem_torus _
  exact Subtype.ext (commute_torus h2 h1)

/-- `z` is the product of four elements of `hHat`. -/
theorem levelTorus_mem_hHat (hθ : ∀ c, θ (θ c) = c) (μ : kˣ)
    (hμ : Units.map (θ : k →* k) μ = μ) {z : fixedGroup k θ}
    (hz : (z : e6Data_valid.minGroup k) = HL (levList μ)) : z ∈ ⨆ i, hHat k θ i := by
  have hf : ∀ n : ℤ, μ ^ n ∈ fixedUnits θ := fun n => by
    rw [mem_fixedUnits]
    have := congrArg Units.val (show Units.map (θ : k →* k) (μ ^ n) = μ ^ n by
      rw [map_zpow, hμ])
    exact this
  let x1 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 1) (μ ^ (3 : ℤ))
  let x3 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 3) (μ ^ (6 : ℤ))
  let x2 : e6Data_valid.minGroup k := hPairE θ (nd 2) (nd 4) (μ ^ (4 : ℤ))
  let x0 : e6Data_valid.minGroup k := hPairE θ (nd 0) (nd 5) (μ ^ (2 : ℤ))
  have hx1 : x1 ∈ hHatE k θ (nf 0) := ⟨⟨_, hf 3⟩, rfl⟩
  have hx3 : x3 ∈ hHatE k θ (nf 1) := ⟨⟨_, hf 6⟩, rfl⟩
  have hx2 : x2 ∈ hHatE k θ (nf 2) := ⟨_, rfl⟩
  have hx0 : x0 ∈ hHatE k θ (nf 3) := ⟨_, rfl⟩
  have e4 : Units.map (θ : k →* k) (μ ^ (4 : ℤ)) = μ ^ (4 : ℤ) := by rw [map_zpow, hμ]
  have e2 : Units.map (θ : k →* k) (μ ^ (2 : ℤ)) = μ ^ (2 : ℤ) := by rw [map_zpow, hμ]
  have hval : x1 * x3 * x2 * x0 = HL (levList μ) := by
    simp only [x1, x3, x2, x0, HL, levList, hPairE, MonoidHom.coe_mk, OneHom.coe_mk,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e4, e2, mul_assoc]
  have m1 : (⟨x1, hHatE_le_fixedGroup θ hθ _ hx1⟩ : fixedGroup k θ) ∈ hHat k θ (nf 0) :=
    Subgroup.mem_subgroupOf.2 hx1
  have m3 : (⟨x3, hHatE_le_fixedGroup θ hθ _ hx3⟩ : fixedGroup k θ) ∈ hHat k θ (nf 1) :=
    Subgroup.mem_subgroupOf.2 hx3
  have m2 : (⟨x2, hHatE_le_fixedGroup θ hθ _ hx2⟩ : fixedGroup k θ) ∈ hHat k θ (nf 2) :=
    Subgroup.mem_subgroupOf.2 hx2
  have m0 : (⟨x0, hHatE_le_fixedGroup θ hθ _ hx0⟩ : fixedGroup k θ) ∈ hHat k θ (nf 3) :=
    Subgroup.mem_subgroupOf.2 hx0
  have e : z = ⟨x1, hHatE_le_fixedGroup θ hθ _ hx1⟩ * ⟨x3, hHatE_le_fixedGroup θ hθ _ hx3⟩ *
      ⟨x2, hHatE_le_fixedGroup θ hθ _ hx2⟩ * ⟨x0, hHatE_le_fixedGroup θ hθ _ hx0⟩ :=
    Subtype.ext (hz.trans hval.symm)
  rw [e]
  exact mul_mem (mul_mem (mul_mem (Subgroup.mem_iSup_of_mem _ m1) (Subgroup.mem_iSup_of_mem _ m3))
    (Subgroup.mem_iSup_of_mem _ m2)) (Subgroup.mem_iSup_of_mem _ m0)

/-- `z` commutes with every weight-`0` twisted root group. -/
theorem z_comm_root0 {z : fixedGroup k θ} {μ : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((μ ^ (α (nd 3)) : kˣ) : k) * c))
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (h0 : β (nf 1) = 0)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) : z * x = x * z := by
  obtain ⟨φ, hφ, hyeq⟩ := exists_decomp_fibreList θ hβ hx
  have hc : ∀ α ∈ fibreList β, (z : e6Data_valid.minGroup k) * φ α *
      (z : e6Data_valid.minGroup k)⁻¹ = φ α := by
    intro α hα
    obtain ⟨c, hcα⟩ := (e6Data_valid.mem_rootGroup k).1 (hφ α hα)
    rw [← hcα, hzx α (mem_fibreList hβ hα).1 c, level_fibre hβ hα, h0]
    simp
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

theorem RadP_eq_levelWs (m : ℤ) :
    RadP k θ m = Datum.RFil (twistedDatum k θ) (levelWs k θ 1) m := by
  unfold RadP Datum.RFil
  refine congrArg (fun w : (Fin (twistedDatum k θ).rank → ℤ) → ℤ =>
    Layer.Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w m) (funext fun β => ?_)
  show β (⟨1, by decide⟩ : Fin (Tag.rank .F4)) = 1 * β (nf 1)
  rw [one_mul]

theorem NegRadP_eq_levelWs (m : ℤ) :
    NegRadP k θ m = Datum.RFil (twistedDatum k θ) (levelWs k θ (-1)) m := by
  unfold NegRadP Datum.RFil
  refine congrArg (fun w : (Fin (twistedDatum k θ).rank → ℤ) → ℤ =>
    Layer.Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w m) (funext fun β => ?_)
  show -(β (⟨1, by decide⟩ : Fin (Tag.rank .F4))) = -1 * β (nf 1)
  rw [neg_one_mul]

theorem orderOf_dvd_four {μ : kˣ} {q : ℕ} (hμ : Units.map (θ : k →* k) μ = μ)
    (hFr : ∀ c, θ c = c ^ q) (hq : q = 5) : orderOf μ ∣ 4 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : ((μ : kˣ) : k) ^ 5 = (μ : k) := by
    have := congrArg Units.val hμ
    simp only [Units.coe_map, MonoidHom.coe_coe] at this
    rw [← hq, ← hFr]; exact this
  apply Units.ext
  have hne : (μ : k) ≠ 0 := μ.ne_zero
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  have : (μ : k) * ((μ : k) ^ 4 - 1) = 0 := by
    calc (μ : k) * ((μ : k) ^ 4 - 1) = (μ : k) ^ 5 - (μ : k) := by ring
      _ = 0 := by rw [h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · exact sub_eq_zero.1 h

/-- **(iii/iv) Level torus** for `²E₆(5)`, proved from the level-torus lemmas. -/
theorem exists_levelTorus_P_proved (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) :
    ∃ z ∈ LeviP k θ hθ, (∀ b ∈ LeviP k θ hθ, z * b = b * z) ∧
      ∀ b ∈ LeviP k θ hθ, IsUnip 5 b → ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        (∀ y ∈ RadP k θ m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ RadP k θ (m + 1) →
          y ∈ RadP k θ (m + 1)) ∧
        (∀ y ∈ NegRadP k θ m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ NegRadP k θ (m + 1) →
          y ∈ NegRadP k θ (m + 1)) := by
  classical
  obtain ⟨μ, hμ, hμo⟩ := exists_mu (q := 5) le_rfl hFr hk
  obtain ⟨z, hz, hzx, hn⟩ := exists_levelTorus_e6t hθ μ hμ
  have hzH := levelTorus_mem_hHat hθ μ hμ hz
  have hcent : ∀ b ∈ LeviP k θ hθ, z * b = b * z := by
    have hle : LeviP k θ hθ ≤ Subgroup.centralizer ({z} : Set (fixedGroup k θ)) := by
      refine sup_le (iSup₂_le fun β hβ x hx => ?_) (iSup_le fun i x hx => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.1 hg]
        exact z_comm_root0 hzx ((mem_roots_iff k θ).1 hβ.1) hβ.2 hx
      · rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.1 hg]
        exact z_comm_hHat hz (Subgroup.mem_iSup_of_mem i hx)
    intro b hb
    exact Subgroup.mem_centralizer_iff.1 (hle hb) z rfl
  refine ⟨z, Subgroup.mem_sup_right hzH, hcent, ?_⟩
  intro b hb hbu m hm1 hm3
  obtain ⟨N, hN⟩ := hbu
  have hord := orderOf_dvd_four (θ := θ) (q := 5) hμ hFr rfl
  have hcop : Nat.Coprime (orderOf μ) (5 ^ N) :=
    Nat.Coprime.pow_right N (Nat.Coprime.coprime_dvd_left hord (by norm_num))
  obtain ⟨⟨hF1, hF1e⟩, ⟨hF2, hF2e⟩⟩ := radFilt_e6t hθ
  have hbN1 := hF1.norm (m + 1) (by omega) hb
  have hbN2 := hF2.norm (m + 1) (by omega) hb
  rw [hF1e] at hbN1
  rw [hF2e] at hbN2
  have hzb : z * b = b * z := hcent b hb
  refine ⟨?_, ?_⟩
  · have := zb_layer_fpf hθ hμ hμo hz hn hzb hN hcop 1 (m : ℤ) (by omega)
      (fun n hn' => by
        have h' : n ∈ RadP k θ ((m : ℤ) + 1) := by rw [RadP_eq_levelWs]; exact hn'
        have := (Subgroup.mem_normalizer_iff.1 hbN1 n).1 h'
        rw [RadP_eq_levelWs] at this
        exact this)
    intro y hy hc
    rw [RadP_eq_levelWs] at hy hc ⊢
    exact this y hy hc
  · have := zb_layer_fpf hθ hμ hμo hz hn hzb hN hcop (-1) (m : ℤ) (by omega)
      (fun n hn' => by
        have h' : n ∈ NegRadP k θ ((m : ℤ) + 1) := by rw [NegRadP_eq_levelWs]; exact hn'
        have := (Subgroup.mem_normalizer_iff.1 hbN2 n).1 h'
        rw [NegRadP_eq_levelWs] at this
        exact this)
    intro y hy hc
    rw [NegRadP_eq_levelWs] at hy hc ⊢
    exact this y hy hc

end CFSG.LeanEval.Ore.TwistedE6Core
