module

public import LeanEval.Ore.Lie.TwistedE6.G.Z0Layer
public import LeanEval.Ore.Lie.TwistedE6.G.RG1
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDefs

/-!
# ²E₆(4), node 0 (²A₅): the central torus element is central in the Levi and fixed-point-free

For `ν` fixed by `θ` with `ν^3 = 1`, `ν ≠ 1`: `z = HL (levList0 ν)` is central in `LeviN (nf 0)`, and
for every unipotent (`2`-power order) `b` of the Levi, `z * b` centralises no nontrivial element of
`RadN (nf 0) 1` or `NegRadN (nf 0) 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem z0_comm_hHat {z : fixedGroup k θ} {ν : kˣ}
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) {h : fixedGroup k θ}
    (hh : h ∈ ⨆ i, hHat k θ i) : z * h = h * z := by
  have h1 : (h : e6Data_valid.minGroup k) ∈ ⨆ a, e6Data_valid.torus k a := hHat_le_torus hh
  have h2 : (z : e6Data_valid.minGroup k) ∈ ⨆ a, e6Data_valid.torus k a := hz ▸ HL_mem_torus _
  exact Subtype.ext (commute_torus h2 h1)

theorem fpf_of_layers_gen {G : Type*} [Group G] (L : ℕ) (F : ℕ → Subgroup G) (hlast : F (L + 1) = ⊥)
    (c : G) (hlayer : ∀ m, 1 ≤ m → m ≤ L → ∀ y ∈ F m, c * y * c⁻¹ * y⁻¹ ∈ F (m + 1) →
      y ∈ F (m + 1)) :
    ∀ y ∈ F 1, c * y = y * c → y = 1 := by
  have key : ∀ m, 1 ≤ m → m ≤ L + 1 → ∀ y ∈ F m, c * y = y * c → y = 1 := by
    intro m hm1 hmL
    induction' h : L + 1 - m with n ih generalizing m
    · have : m = L + 1 := by omega
      subst this
      intro y hy _
      rw [hlast] at hy
      exact Subgroup.mem_bot.1 hy
    · intro y hy hcomm
      have hm3 : m ≤ L := by omega
      have h1 : c * y * c⁻¹ * y⁻¹ ∈ F (m + 1) := by
        have : c * y * c⁻¹ * y⁻¹ = 1 := by rw [hcomm]; group
        rw [this]; exact one_mem _
      exact ih (m + 1) (by omega) (by omega) (by omega) y (hlayer m hm1 hm3 y hy h1) hcomm
  exact key 1 le_rfl (by omega)

theorem RadN0_eq (m : ℤ) :
    RadN k θ (nf 0) m = Datum.RFil (twistedDatum k θ) (levelWs0 k θ 1) m := by
  unfold RadN Datum.RFil
  refine congrArg (fun w : (Fin (twistedDatum k θ).rank → ℤ) → ℤ =>
    Layer.Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w m) (funext fun β => ?_)
  show β (nf 0) = 1 * β (nf 0)
  rw [one_mul]

theorem NegRadN0_eq (m : ℤ) :
    NegRadN k θ (nf 0) m = Datum.RFil (twistedDatum k θ) (levelWs0 k θ (-1)) m := by
  unfold NegRadN Datum.RFil
  refine congrArg (fun w : (Fin (twistedDatum k θ).rank → ℤ) → ℤ =>
    Layer.Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w m) (funext fun β => ?_)
  show -(β (nf 0)) = -1 * β (nf 0)
  rw [neg_one_mul]

/-- The central torus element of the node-0 Levi, central and fixed-point-free on the radicals
when multiplied by a unipotent element of the Levi. -/
theorem node0_central (hθ : ∀ c, θ (θ c) = c) (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν)
    (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1) :
    ∃ z ∈ LeviN k θ (nf 0) hθ, (z : e6Data_valid.minGroup k) = HL (levList0 ν) ∧
      (∀ b ∈ LeviN k θ (nf 0) hθ, z * b = b * z) ∧
      ∀ b ∈ LeviN k θ (nf 0) hθ, IsUnip 2 b →
        (∀ y ∈ RadN k θ (nf 0) 1, (z * b) * y = y * (z * b) → y = 1) ∧
        (∀ y ∈ NegRadN k θ (nf 0) 1, (z * b) * y = y * (z * b) → y = 1) := by
  classical
  have hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → ν ^ l ≠ 1 := by
    intro l h1 h2
    interval_cases l
    · simpa using hν1
    · exact hν2
  obtain ⟨z, hz, hzH, hzx, hn⟩ := exists_central0 hθ ν hν
  have hcent : ∀ b ∈ LeviN k θ (nf 0) hθ, z * b = b * z := by
    have hle : LeviN k θ (nf 0) hθ ≤ Subgroup.centralizer ({z} : Set (fixedGroup k θ)) := by
      refine sup_le (iSup₂_le fun β hβ x hx => ?_) (iSup_le fun i x hx => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.1 hg]
        exact z_comm_root0' hzx ((mem_roots_iff k θ).1 hβ.1) hβ.2 hx
      · rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.1 hg]
        exact z0_comm_hHat hz (Subgroup.mem_iSup_of_mem i hx)
    intro b hb
    exact Subgroup.mem_centralizer_iff.1 (hle hb) z rfl
  refine ⟨z, Subgroup.mem_sup_right hzH, hz, hcent, ?_⟩
  intro b hb hbu
  obtain ⟨N, hN⟩ := hbu
  have hord : orderOf ν ∣ 3 := orderOf_dvd_iff_pow_eq_one.2 hν3
  have hcop : Nat.Coprime (orderOf ν) (2 ^ N) :=
    Nat.Coprime.pow_right N (Nat.Coprime.coprime_dvd_left hord (by norm_num))
  obtain ⟨⟨hF1, hF1e⟩, ⟨hF2, hF2e⟩⟩ := radFilt_N hθ (nf 0)
  have hL : Lmax (nf 0) = 2 := rfl
  have hzb : z * b = b * z := hcent b hb
  have lay1 : ∀ m, 1 ≤ m → m ≤ Lmax (nf 0) → ∀ y ∈ hF1.F m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ hF1.F (m + 1) →
      y ∈ hF1.F (m + 1) := by
    intro m hm1 hm3 y hy hc
    have hbN1 := hF1.norm (m + 1) (by omega) hb
    rw [hF1e] at hbN1
    have := zb_layer_fpf0 hμo hθ hν hz hn hzb hN hcop 1 (m : ℤ) (by omega)
      (fun n hn' => by
        have h' : n ∈ RadN k θ (nf 0) ((m : ℤ) + 1) := by rw [RadN0_eq]; exact hn'
        have := (Subgroup.mem_normalizer_iff.1 hbN1 n).1 h'
        rw [RadN0_eq] at this
        exact this)
    rw [hF1e] at hy hc ⊢
    rw [RadN0_eq] at hy hc ⊢
    exact this y hy hc
  have lay2 : ∀ m, 1 ≤ m → m ≤ Lmax (nf 0) → ∀ y ∈ hF2.F m, z * b * y * (z * b)⁻¹ * y⁻¹ ∈ hF2.F (m + 1) →
      y ∈ hF2.F (m + 1) := by
    intro m hm1 hm3 y hy hc
    have hbN2 := hF2.norm (m + 1) (by omega) hb
    rw [hF2e] at hbN2
    have := zb_layer_fpf0 hμo hθ hν hz hn hzb hN hcop (-1) (m : ℤ) (by omega)
      (fun n hn' => by
        have h' : n ∈ NegRadN k θ (nf 0) ((m : ℤ) + 1) := by rw [NegRadN0_eq]; exact hn'
        have := (Subgroup.mem_normalizer_iff.1 hbN2 n).1 h'
        rw [NegRadN0_eq] at this
        exact this)
    rw [hF2e] at hy hc ⊢
    rw [NegRadN0_eq] at hy hc ⊢
    exact this y hy hc
  have H1 := fpf_of_layers_gen (Lmax (nf 0)) hF1.F hF1.last (z * b) lay1
  have H2 := fpf_of_layers_gen (Lmax (nf 0)) hF2.F hF2.last (z * b) lay2
  rw [hF1.first] at H1
  rw [hF2.first] at H2
  exact ⟨H1, H2⟩

end CFSG.LeanEval.Ore.TwistedE6Core
