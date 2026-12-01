module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePTorus
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevel

/-!
# ²E₆(4), node 0 (²A₅): the central torus `z = ω₂^∨(ν)` of the Levi

`z = ∏_a hm_a(ν^{e_a})`, `e = ω₂^∨ = (1,2,2,3,2,1)` (the highest root, in the coroot lattice), acts on
every `E₆` root group `X_α` by `ν^{α₂-coefficient of α}`; the levels are `-2..2`.  The relative F4
level of node 0 is the coefficient of `nd 1` (θ-fixed).  Analogue of `RoutePTorus.lean` for node 1.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- `⟨α, ω₂^∨⟩ = α₂`-coefficient, for every `E₆` root. -/
theorem coweight0_level : ∀ γ ∈ rootFinset Tag.E6,
    1 * MinData.toWeight γ (nd 0) + 2 * MinData.toWeight γ (nd 1) + 2 * MinData.toWeight γ (nd 2)
      + 3 * MinData.toWeight γ (nd 3) + 2 * MinData.toWeight γ (nd 4)
      + 1 * MinData.toWeight γ (nd 5) = γ (nd 1) ∧ |γ (nd 1)| ≤ 2 := by
  decide +kernel

/-- the parameter list of the central torus of the node-0 Levi -/
@[expose] def levList0 (ν : kˣ) : List (Fin (Tag.rank .E6) × kˣ) :=
  [(nd 1, ν ^ (2 : ℤ)), (nd 3, ν ^ (3 : ℤ)), (nd 2, ν ^ (2 : ℤ)), (nd 4, ν ^ (2 : ℤ)),
    (nd 0, ν ^ (1 : ℤ)), (nd 5, ν ^ (1 : ℤ))]

theorem HLchar_levList0 (ν : kˣ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    HLchar (levList0 ν) γ = ν ^ (γ (nd 1)) := by
  rw [← (coweight0_level γ (mem_rootFinset.2 hγ)).1]
  simp only [HLchar, levList0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← zpow_mul, ← zpow_add]
  congr 1
  ring

theorem proj_nf0 (γ : Fin (Tag.rank .E6) → ℤ) : proj γ (nf 0) = γ (nd 1) := by
  change orbitSum orbitMap γ (nf 0) = γ (nd 1)
  unfold orbitSum
  have : Finset.univ.filter (fun j : Fin (Tag.rank .E6) => orbitMap j = nf 0) = {nd 1} := by
    decide +kernel
  rw [this, Finset.sum_singleton]

theorem level_fibre0 {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) {γ : Fin (Tag.rank .E6) → ℤ}
    (hγ : γ ∈ fibreList β) : γ (nd 1) = β (nf 0) := by
  obtain ⟨-, hp⟩ := mem_fibreList hβ hγ
  have := proj_nf0 γ
  rw [hp] at this
  exact this.symm

theorem level_abs_le0 {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) : |β (nf 0)| ≤ 2 := by
  obtain ⟨hr, hp⟩ := liftRoot_spec hβ
  have := proj_nf0 (liftRoot β)
  rw [hp] at this
  rw [this]
  exact (coweight0_level _ (mem_rootFinset.2 hr)).2

theorem exists_central0 (hθ : ∀ c, θ (θ c) = c) (ν : kˣ)
    (hν : Units.map (θ : k →* k) ν = ν) :
    ∃ z : fixedGroup k θ, (z : e6Data_valid.minGroup k) = HL (levList0 ν) ∧ z ∈ ⨆ i, hHat k θ i ∧
      (∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
        (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c)) ∧
      ∀ β, IsRoot .F4 β → ∀ x ∈ twistedRootGroup k θ β, z * x * z⁻¹ ∈ twistedRootGroup k θ β := by
  have hf : ∀ n : ℤ, ν ^ n ∈ fixedUnits θ := fun n => by
    rw [mem_fixedUnits]
    have := congrArg Units.val (show Units.map (θ : k →* k) (ν ^ n) = ν ^ n by
      rw [map_zpow, hν])
    exact this
  let x1 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 1) (ν ^ (2 : ℤ))
  let x3 : e6Data_valid.minGroup k := e6Data_valid.hm k (nd 3) (ν ^ (3 : ℤ))
  let x2 : e6Data_valid.minGroup k := hPairE θ (nd 2) (nd 4) (ν ^ (2 : ℤ))
  let x0 : e6Data_valid.minGroup k := hPairE θ (nd 0) (nd 5) (ν ^ (1 : ℤ))
  have hx1 : x1 ∈ hHatE k θ (nf 0) := ⟨⟨_, hf 2⟩, rfl⟩
  have hx3 : x3 ∈ hHatE k θ (nf 1) := ⟨⟨_, hf 3⟩, rfl⟩
  have hx2 : x2 ∈ hHatE k θ (nf 2) := ⟨_, rfl⟩
  have hx0 : x0 ∈ hHatE k θ (nf 3) := ⟨_, rfl⟩
  have hz : x1 * x3 * x2 * x0 ∈ fixedGroup k θ :=
    mul_mem (mul_mem (mul_mem (hHatE_le_fixedGroup θ hθ _ hx1) (hHatE_le_fixedGroup θ hθ _ hx3))
      (hHatE_le_fixedGroup θ hθ _ hx2)) (hHatE_le_fixedGroup θ hθ _ hx0)
  have e2 : Units.map (θ : k →* k) (ν ^ (2 : ℤ)) = ν ^ (2 : ℤ) := by rw [map_zpow, hν]
  have e1 : Units.map (θ : k →* k) (ν ^ (1 : ℤ)) = ν ^ (1 : ℤ) := by rw [map_zpow, hν]
  have hval : x1 * x3 * x2 * x0 = HL (levList0 ν) := by
    simp only [x1, x3, x2, x0, HL, levList0, hPairE, MonoidHom.coe_mk, OneHom.coe_mk,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e2, e1, mul_assoc]
  let a1 : fixedGroup k θ := ⟨x1, hHatE_le_fixedGroup θ hθ _ hx1⟩
  let a3 : fixedGroup k θ := ⟨x3, hHatE_le_fixedGroup θ hθ _ hx3⟩
  let a2 : fixedGroup k θ := ⟨x2, hHatE_le_fixedGroup θ hθ _ hx2⟩
  let a0 : fixedGroup k θ := ⟨x0, hHatE_le_fixedGroup θ hθ _ hx0⟩
  have m1 : a1 ∈ hHat k θ (nf 0) := Subgroup.mem_subgroupOf.2 hx1
  have m3 : a3 ∈ hHat k θ (nf 1) := Subgroup.mem_subgroupOf.2 hx3
  have m2 : a2 ∈ hHat k θ (nf 2) := Subgroup.mem_subgroupOf.2 hx2
  have m0 : a0 ∈ hHat k θ (nf 3) := Subgroup.mem_subgroupOf.2 hx0
  refine ⟨⟨_, hz⟩, hval, ?_, fun α hα c => ?_, fun β hβ x hx => ?_⟩
  · have e : (⟨_, hz⟩ : fixedGroup k θ) = a1 * a3 * a2 * a0 := rfl
    rw [e]
    exact mul_mem (mul_mem (mul_mem (Subgroup.mem_iSup_of_mem _ m1)
      (Subgroup.mem_iSup_of_mem _ m3)) (Subgroup.mem_iSup_of_mem _ m2))
      (Subgroup.mem_iSup_of_mem _ m0)
  · change x1 * x3 * x2 * x0 * _ * (x1 * x3 * x2 * x0)⁻¹ = _
    rw [hval, HL_conj hα, HLchar_levList0 ν hα]
  · have e : (⟨_, hz⟩ : fixedGroup k θ) = a1 * a3 * a2 * a0 := rfl
    rw [e]
    have e2 : a1 * a3 * a2 * a0 * x * (a1 * a3 * a2 * a0)⁻¹ =
        a1 * (a3 * (a2 * (a0 * x * a0⁻¹) * a2⁻¹) * a3⁻¹) * a1⁻¹ := by group
    rw [e2]
    exact hHat_conj_mem θ _ hβ m1 (hHat_conj_mem θ _ hβ m3 (hHat_conj_mem θ _ hβ m2
      (hHat_conj_mem θ _ hβ m0 hx)))

/-- `z` commutes with every weight-`0` (w.r.t. `nf 0`) twisted root group. -/
theorem z_comm_root0' {z : fixedGroup k θ} {ν : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (h0 : β (nf 0) = 0)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) : z * x = x * z := by
  obtain ⟨φ, hφ, hyeq⟩ := exists_decomp_fibreList θ hβ hx
  have hc : ∀ α ∈ fibreList β, (z : e6Data_valid.minGroup k) * φ α *
      (z : e6Data_valid.minGroup k)⁻¹ = φ α := by
    intro α hα
    obtain ⟨c, hcα⟩ := (e6Data_valid.mem_rootGroup k).1 (hφ α hα)
    rw [← hcα, hzx α (mem_fibreList hβ hα).1 c, level_fibre0 hβ hα, h0]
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

end CFSG.LeanEval.Ore.TwistedE6G
