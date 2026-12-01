module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusLayer2

/-!
# ²E₆ route P (iv), second half: from `z` to `z·b`

`pow_comm_mem`: if `g` normalises `N` and `[g,y] ∈ N` then `[gⁿ,y] ∈ N`.
`HL_pow`, `levList_pow`: `(HL (levList μ))ⁿ = HL (levList (μⁿ))`, so `zᴾ` is the level torus of `μᴾ`.
`zb_layer_fpf`: `z·b` (b commuting with `z`, `bᴾ = 1`, `P` coprime to the order of `μ`, `b` normalising
`RFil (l+1)`) is fixed point free on the layer `RFil l / RFil (l+1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

theorem pow_comm_mem {G : Type*} [Group G] {N : Subgroup G} {g y : G}
    (hg : ∀ n ∈ N, g * n * g⁻¹ ∈ N) (h : g * y * g⁻¹ * y⁻¹ ∈ N) :
    ∀ n : ℕ, g ^ n * y * (g ^ n)⁻¹ * y⁻¹ ∈ N := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : g ^ (n + 1) * y * (g ^ (n + 1))⁻¹ * y⁻¹ =
        g * (g ^ n * y * (g ^ n)⁻¹ * y⁻¹) * g⁻¹ * (g * y * g⁻¹ * y⁻¹) := by
      rw [pow_succ']; group
    rw [e]
    exact N.mul_mem (hg _ ih) h

theorem mul_pow_of_pow_eq_one {G : Type*} [Group G] {z b : G} (hc : z * b = b * z) {P : ℕ}
    (hb : b ^ P = 1) : (z * b) ^ P = z ^ P := by
  rw [(show Commute z b from hc).mul_pow, hb, mul_one]

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem commute_hm_HL (a : Fin (Tag.rank .E6)) (t : kˣ) :
    ∀ l : List (Fin (Tag.rank .E6) × kˣ), Commute (e6Data_valid.hm k a t) (HL l)
  | [] => by simp [HL]
  | p :: l => by
    have e : HL (p :: l) = e6Data_valid.hm k p.1 p.2 * HL l := by simp [HL]
    rw [e]
    exact (hm_commute a p.1 t p.2).mul_right (commute_hm_HL a t l)

theorem HL_pow (n : ℕ) : ∀ l : List (Fin (Tag.rank .E6) × kˣ),
    (HL l : e6Data_valid.minGroup k) ^ n = HL (l.map fun p => (p.1, p.2 ^ n))
  | [] => by simp [HL]
  | p :: l => by
    have e : HL (p :: l) = e6Data_valid.hm k p.1 p.2 * HL l := by simp [HL]
    have e2 : HL ((p :: l).map fun p => (p.1, p.2 ^ n)) =
        e6Data_valid.hm k p.1 (p.2 ^ n) * HL (l.map fun p => (p.1, p.2 ^ n)) := by simp [HL]
    rw [e, e2, (commute_hm_HL p.1 p.2 l).mul_pow, HL_pow n l]
    congr 1
    exact ((e6Data_valid.hHom k p.1).map_pow p.2 n).symm

theorem levList_pow (μ : kˣ) (n : ℕ) :
    (levList μ).map (fun p => (p.1, p.2 ^ n)) = levList (μ ^ n) := by
  have pz : ∀ c : ℤ, (μ ^ c) ^ n = (μ ^ n) ^ c := fun c => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [levList, List.map_cons, List.map_nil, pz]

variable (hθ : ∀ c, θ (θ c) = c) {μ : kˣ} (hμ : Units.map (θ : k →* k) μ = μ)
  (hμo : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → μ ^ l ≠ 1)

include hθ hμ hμo in
/-- **`zb_layer_fpf`.** -/
theorem zb_layer_fpf {z : fixedGroup k θ} (hz : (z : e6Data_valid.minGroup k) = HL (levList μ))
    (hn : ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β)
    {b : fixedGroup k θ} (hzb : z * b = b * z) {P : ℕ} (hbP : b ^ P = 1)
    (hcop : Nat.Coprime (orderOf μ) P) (s : ℤ) (l : ℤ) (hl : 1 ≤ l)
    (hbN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1),
      b * n * b⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1)) :
    ∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) l,
      (z * b) * y * (z * b)⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) := by
  intro y hy hcomm
  have hμP : Units.map (θ : k →* k) (μ ^ P) = μ ^ P := by rw [map_pow, hμ]
  have hμoP : ∀ l' : ℕ, 1 ≤ l' → l' ≤ 3 → (μ ^ P) ^ l' ≠ 1 := by
    intro l' h1 h3 h
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at h
    have := (Nat.Coprime.dvd_of_dvd_mul_left hcop h)
    exact hμo l' h1 h3 (orderOf_dvd_iff_pow_eq_one.1 this)
  obtain ⟨z', hz', hz'x, hz'n⟩ := exists_levelTorus_e6t hθ (μ ^ P) hμP
  have hzP : z' = z ^ P := by
    apply Subtype.ext
    rw [hz', Subgroup.coe_pow, hz, HL_pow, levList_pow]
  have hzbP : (z * b) ^ P = z' := by rw [mul_pow_of_pow_eq_one hzb hbP, hzP]
  -- `z * b` normalises the filtration
  have hzN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1),
      z * n * z⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) := by
    have hle : Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) ≤
        (Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1)).comap (MulAut.conj z).toMonoidHom :=
      iSup₂_le fun β hβ x hx => Subgroup.mem_comap.2
        (Layer.mem_Fil _ _ _ hβ.1 hβ.2 (hn β (isRoot_of_mem_twistedDatum_roots θ hβ.1) x hx))
    exact fun n hn' => hle hn'
  have hgN : ∀ n ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1),
      (z * b) * n * (z * b)⁻¹ ∈ Datum.RFil (twistedDatum k θ) (levelWs k θ s) (l + 1) := by
    intro n hn'
    have e : (z * b) * n * (z * b)⁻¹ = z * (b * n * b⁻¹) * z⁻¹ := by group
    rw [e]
    exact hzN _ (hbN n hn')
  have hP := pow_comm_mem hgN hcomm P
  rw [hzbP] at hP
  exact z_layer_fpf hμoP hz' hz'n s l hl y hy hP

end CFSG.LeanEval.Ore.TwistedE6G
