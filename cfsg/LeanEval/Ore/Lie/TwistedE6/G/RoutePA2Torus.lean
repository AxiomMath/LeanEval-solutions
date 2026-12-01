module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorusPow

/-!
# ²E₆: general θ-symmetric torus elements and their action on root groups

`symList θ t0 t1 t2 t3 = [(1,t1),(3,t3),(2,t2),(4,θ t2),(0,t0),(5,θ t0)]` with `t1, t3` fixed units:
`exists_symTorus` gives `z ∈ fixedGroup k θ` with `z = HL (symList …)`, acting on `x_γ(c)` by the scalar
`HLchar (symList …) γ`, and normalising every twisted root group.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

@[expose] def symList (θ : k →+* k) (t0 t1 t2 t3 : kˣ) : List (Fin (Tag.rank .E6) × kˣ) :=
  [(nd 1, t1), (nd 3, t3), (nd 2, t2), (nd 4, Units.map (θ : k →* k) t2), (nd 0, t0),
    (nd 5, Units.map (θ : k →* k) t0)]

theorem exists_symTorus (hθ : ∀ c, θ (θ c) = c) (t0 t1 t2 t3 : kˣ)
    (h1 : t1 ∈ fixedUnits θ) (h3 : t3 ∈ fixedUnits θ) :
    ∃ z : fixedGroup k θ, (z : e6Data_valid.minGroup k) = HL (symList θ t0 t1 t2 t3) ∧
      (∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
        (z : e6Data_valid.minGroup k)⁻¹ =
          e6Data_valid.xm k α ((HLchar (symList θ t0 t1 t2 t3) α : k) * c)) ∧
      ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β := by
  let x1 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 1) t1
  let x3 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 3) t3
  let x2 : e6Data_valid.minGroup k := hPairE θ (nd 2) (nd 4) t2
  let x0 : e6Data_valid.minGroup k := hPairE θ (nd 0) (nd 5) t0
  have hx1 : x1 ∈ hHatE k θ (nf 0) := ⟨⟨_, h1⟩, rfl⟩
  have hx3 : x3 ∈ hHatE k θ (nf 1) := ⟨⟨_, h3⟩, rfl⟩
  have hx2 : x2 ∈ hHatE k θ (nf 2) := ⟨_, rfl⟩
  have hx0 : x0 ∈ hHatE k θ (nf 3) := ⟨_, rfl⟩
  have hz : x1 * x3 * x2 * x0 ∈ fixedGroup k θ :=
    mul_mem (mul_mem (mul_mem (hHatE_le_fixedGroup θ hθ _ hx1) (hHatE_le_fixedGroup θ hθ _ hx3))
      (hHatE_le_fixedGroup θ hθ _ hx2)) (hHatE_le_fixedGroup θ hθ _ hx0)
  have hval : x1 * x3 * x2 * x0 = HL (symList θ t0 t1 t2 t3) := by
    simp only [x1, x3, x2, x0, HL, symList, hPairE, MonoidHom.coe_mk, OneHom.coe_mk,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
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
    rw [hval, HL_conj hα]
  · have e : (⟨_, hz⟩ : fixedGroup k θ) = a1 * a3 * a2 * a0 := rfl
    rw [e]
    have e2 : a1 * a3 * a2 * a0 * x * (a1 * a3 * a2 * a0)⁻¹ =
        a1 * (a3 * (a2 * (a0 * x * a0⁻¹) * a2⁻¹) * a3⁻¹) * a1⁻¹ := by group
    rw [e2]
    exact hHat_conj_mem θ _ hβ m1 (hHat_conj_mem θ _ hβ m3 (hHat_conj_mem θ _ hβ m2
      (hHat_conj_mem θ _ hβ m0 hx)))

theorem toWeight_single (i j : Fin (Tag.rank .E6)) :
    MinData.toWeight (Pi.single i (1 : ℤ)) j = Tag.cartan .E6 j i := by
  simp [MinData.toWeight, Pi.single_apply]

theorem toWeight_add (u v : Fin (Tag.rank .E6) → ℤ) (j : Fin (Tag.rank .E6)) :
    MinData.toWeight (u + v) j = MinData.toWeight u j + MinData.toWeight v j := by
  simp [MinData.toWeight, mul_add, Finset.sum_add_distrib]

/-- the A2(q²) torus: `t₀ = e²`, `t₂ = e`, `t₁ = t₃ = 1` -/
@[expose] def a2List (θ : k →+* k) (e : kˣ) : List (Fin (Tag.rank .E6) × kˣ) :=
  symList θ (e ^ 2) 1 e 1

theorem HLchar_symList (t0 t1 t2 t3 : kˣ) (γ : Fin (Tag.rank .E6) → ℤ) :
    HLchar (symList θ t0 t1 t2 t3) γ =
      t1 ^ MinData.toWeight γ (nd 1) * t3 ^ MinData.toWeight γ (nd 3) *
        t2 ^ MinData.toWeight γ (nd 2) * (Units.map (θ : k →* k) t2) ^ MinData.toWeight γ (nd 4) *
        t0 ^ MinData.toWeight γ (nd 0) * (Units.map (θ : k →* k) t0) ^ MinData.toWeight γ (nd 5) := by
  simp [HLchar, symList, mul_assoc]

section chars

variable (θ) (e : kˣ)

theorem a2char_0 : HLchar (a2List θ e) (Pi.single (nd 0) 1) = e ^ 3 := by
  have h0 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 0) = 2 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 2) = -1 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 3) = 0 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp
  group

theorem a2char_2 : HLchar (a2List θ e) (Pi.single (nd 2) 1) = 1 := by
  have h0 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 0) = -1 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 2) = 2 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp

theorem a2char_02 :
    HLchar (a2List θ e) (Pi.single (nd 0) 1 + Pi.single (nd 2) 1) = e ^ 3 := by
  have h0 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 0) = 1 := by
    decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 1) = 0 := by
    decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 2) = 1 := by
    decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 3) = -1 := by
    decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 4) = 0 := by
    decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ) + Pi.single (nd 2) 1) (nd 5) = 0 := by
    decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp
  group

theorem a2char_5 :
    HLchar (a2List θ e) (Pi.single (nd 5) 1) = Units.map (θ : k →* k) (e ^ 3) := by
  have h0 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 3) = 0 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 4) = -1 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 5) = 2 := by decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5, map_pow]
  simp only [map_pow, zpow_zero, zpow_neg, zpow_one, mul_one, one_mul]
  group

theorem a2char_4 : HLchar (a2List θ e) (Pi.single (nd 4) 1) = 1 := by
  have h0 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 4) = 2 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 5) = -1 := by decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp

theorem a2char_1 : HLchar (a2List θ e) (Pi.single (nd 1) 1) = 1 := by
  have h0 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 1) = 2 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [a2List, HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp

end chars

/-- **A2 torus.** -/
theorem exists_A2torus (hθ : ∀ c, θ (θ c) = c) (e : kˣ) :
    ∃ t : fixedGroup k θ, (t : e6Data_valid.minGroup k) = HL (a2List θ e) ∧
      (∀ α, IsRoot .E6 α → ∀ c : k, (t : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
        (t : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α ((HLchar (a2List θ e) α : k) * c)) ∧
      ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, t * x * t⁻¹ ∈ twistedRootGroup k θ β :=
  exists_symTorus hθ (e ^ 2) 1 e 1 (one_mem _) (one_mem _)

end CFSG.LeanEval.Ore.TwistedE6G
