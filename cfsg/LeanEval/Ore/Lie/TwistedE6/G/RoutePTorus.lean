module

public import LeanEval.Ore.Lie.TwistedE6.G.Reg

/-!
# ²E₆ route P (iii): the level torus

`z = ∏_a hm_a(μ^{e_a})`, `e = ω₄^∨ = (2,3,4,6,4,2)` (the fundamental coweight of the branch node α₄,
which lies in the coroot lattice since `ω₄ ∈ Q(E₆)`), acts on every `E₆` root group `X_α` by
`μ^{α₄-coefficient of α}`.  The levels are `-3..3`, so for `μ ∈ F_q^×` of order `q - 1 ≥ 4`
(`q ≥ 5`) all nonzero levels act nontrivially.  The relative F4 level of node 1 is the coefficient
of the F4 node 1 = E6 node `nd 3` (θ-fixed).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- `⟨α, ω₄^∨⟩ = α₄`-coefficient, for every `E₆` root. -/
theorem coweight_level : ∀ γ ∈ rootFinset Tag.E6,
    2 * MinData.toWeight γ (nd 0) + 3 * MinData.toWeight γ (nd 1) + 4 * MinData.toWeight γ (nd 2)
      + 6 * MinData.toWeight γ (nd 3) + 4 * MinData.toWeight γ (nd 4)
      + 2 * MinData.toWeight γ (nd 5) = γ (nd 3) ∧ |γ (nd 3)| ≤ 3 := by
  decide +kernel

/-- the parameter list of the level torus -/
@[expose] def levList (μ : kˣ) : List (Fin (Tag.rank .E6) × kˣ) :=
  [(nd 1, μ ^ (3 : ℤ)), (nd 3, μ ^ (6 : ℤ)), (nd 2, μ ^ (4 : ℤ)), (nd 4, μ ^ (4 : ℤ)),
    (nd 0, μ ^ (2 : ℤ)), (nd 5, μ ^ (2 : ℤ))]

theorem HLchar_levList (μ : kˣ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    HLchar (levList μ) γ = μ ^ (γ (nd 3)) := by
  rw [← (coweight_level γ (mem_rootFinset.2 hγ)).1]
  simp only [HLchar, levList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem exists_levelTorus_e6t (hθ : ∀ c, θ (θ c) = c) (μ : kˣ)
    (hμ : Units.map (θ : k →* k) μ = μ) :
    ∃ z : fixedGroup k θ, (z : e6Data_valid.minGroup k) = HL (levList μ) ∧
      (∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
        (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((μ ^ (α (nd 3)) : kˣ) : k) * c)) ∧
      ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β := by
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
  have hz : x1 * x3 * x2 * x0 ∈ fixedGroup k θ :=
    mul_mem (mul_mem (mul_mem (hHatE_le_fixedGroup θ hθ _ hx1) (hHatE_le_fixedGroup θ hθ _ hx3))
      (hHatE_le_fixedGroup θ hθ _ hx2)) (hHatE_le_fixedGroup θ hθ _ hx0)
  have e4 : Units.map (θ : k →* k) (μ ^ (4 : ℤ)) = μ ^ (4 : ℤ) := by rw [map_zpow, hμ]
  have e2 : Units.map (θ : k →* k) (μ ^ (2 : ℤ)) = μ ^ (2 : ℤ) := by rw [map_zpow, hμ]
  have hval : x1 * x3 * x2 * x0 = HL (levList μ) := by
    simp only [x1, x3, x2, x0, HL, levList, hPairE, MonoidHom.coe_mk, OneHom.coe_mk,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e4, e2, mul_assoc]
  let a1 : fixedGroup k θ := ⟨x1, hHatE_le_fixedGroup θ hθ _ hx1⟩
  let a3 : fixedGroup k θ := ⟨x3, hHatE_le_fixedGroup θ hθ _ hx3⟩
  let a2 : fixedGroup k θ := ⟨x2, hHatE_le_fixedGroup θ hθ _ hx2⟩
  let a0 : fixedGroup k θ := ⟨x0, hHatE_le_fixedGroup θ hθ _ hx0⟩
  have m1 : a1 ∈ hHat k θ (nf 0) := Subgroup.mem_subgroupOf.2 hx1
  have m3 : a3 ∈ hHat k θ (nf 1) := Subgroup.mem_subgroupOf.2 hx3
  have m2 : a2 ∈ hHat k θ (nf 2) := Subgroup.mem_subgroupOf.2 hx2
  have m0 : a0 ∈ hHat k θ (nf 3) := Subgroup.mem_subgroupOf.2 hx0
  refine ⟨⟨_, hz⟩, hval, fun α hα c => ?_, fun β hβ x hx => ?_⟩
  · change x1 * x3 * x2 * x0 * _ * (x1 * x3 * x2 * x0)⁻¹ = _
    rw [hval, HL_conj hα, HLchar_levList μ hα]
  · have e : (⟨_, hz⟩ : fixedGroup k θ) = a1 * a3 * a2 * a0 := rfl
    rw [e]
    have e2 : a1 * a3 * a2 * a0 * x * (a1 * a3 * a2 * a0)⁻¹ =
        a1 * (a3 * (a2 * (a0 * x * a0⁻¹) * a2⁻¹) * a3⁻¹) * a1⁻¹ := by group
    rw [e2]
    exact hHat_conj_mem θ _ hβ m1 (hHat_conj_mem θ _ hβ m3 (hHat_conj_mem θ _ hβ m2
      (hHat_conj_mem θ _ hβ m0 hx)))

variable {q : ℕ}

/-- `μ ∈ F_q^×` of order `q - 1`: `μ^l ≠ 1` for `1 ≤ l ≤ 3` once `q ≥ 5`. -/
theorem exists_mu (hq : 5 ≤ q) (hFr : ∀ c, θ c = c ^ q) (hcard : Nat.card k = q ^ 2) :
    ∃ μ : kˣ, Units.map (θ : k →* k) μ = μ ∧ ∀ l : ℕ, 1 ≤ l → l ≤ 3 → μ ^ l ≠ 1 := by
  obtain ⟨g, hord⟩ := exists_generator_ord (q := q) hcard
  have hfix := fixed_zpow hFr (g := g) hord (by omega) 1
  rw [mem_fixedUnits] at hfix
  refine ⟨g ^ (1 * ((q : ℤ) + 1)), Units.ext (by simpa using hfix), fun l hl1 hl3 h => ?_⟩
  have h1 : g ^ ((q + 1) * l) = 1 := by
    have : (g ^ (1 * ((q : ℤ) + 1))) ^ l = g ^ ((q + 1) * l) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast]; congr 1; push_cast; ring
    rw [← this]; exact h
  rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
  have e : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega
  rw [e] at h1
  have h2 := Nat.dvd_of_mul_dvd_mul_left (by omega) h1
  have := Nat.le_of_dvd (by omega) h2
  omega

end CFSG.LeanEval.Ore.TwistedE6G
