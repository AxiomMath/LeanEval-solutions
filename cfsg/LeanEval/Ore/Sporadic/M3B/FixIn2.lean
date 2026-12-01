module

public import LeanEval.Ore.Sporadic.M3B.FixIn1
public import LeanEval.Ore.Sporadic.M3B.StepZW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal

/-!
# M3B P14 (generic): `FixUniqueIn` from a centralizer bound and fusion, and centralizer sizes of conjugates
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

/-- `FixUniqueIn` from `C_C(x) ≤ H` and `H`-fusion of the `C`-conjugates of `x` lying in `H` -/
theorem fixUniqueIn_of_centralizer {G : Type*} [Group G] {H C : Subgroup G} {x : G} (hHC : H ≤ C)
    (hcent : Subgroup.centralizer ({x} : Set G) ⊓ C ≤ H)
    (hf : ∀ a ∈ C, a⁻¹ * x * a ∈ H → ∃ h ∈ H, a⁻¹ * x * a = h⁻¹ * x * h) :
    FixUniqueIn H C x := by
  intro a ha hxa
  obtain ⟨h, hh, e⟩ := hf a ha hxa
  have hc : a * h⁻¹ ∈ Subgroup.centralizer ({x} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    have : h * (a⁻¹ * x * a) * h⁻¹ = x := by rw [e]; group
    calc x * (a * h⁻¹) = a * h⁻¹ * (h * (a⁻¹ * x * a) * h⁻¹) := by group
      _ = a * h⁻¹ * x := by rw [this]
  have hcC : a * h⁻¹ ∈ C := by
    refine C.mul_mem ha ?_
    exact C.inv_mem (hHC hh)
  have := hcent (Subgroup.mem_inf.2 ⟨hc, hcC⟩)
  simpa using H.mul_mem this hh

theorem card_conj_le {G : Type*} [Group G] [Finite G] (C : Subgroup G) (x a : G) (ha : a ∈ C) :
    Nat.card ↥(Subgroup.centralizer ({a⁻¹ * x * a} : Set G) ⊓ C) ≤
      Nat.card ↥(Subgroup.centralizer ({x} : Set G) ⊓ C) := by
  refine Nat.card_le_card_of_injective
    (fun g : ↥(Subgroup.centralizer ({a⁻¹ * x * a} : Set G) ⊓ C) =>
      (⟨a * g.1 * a⁻¹, ?_⟩ : ↥(Subgroup.centralizer ({x} : Set G) ⊓ C))) ?_
  · obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 g.2
    refine Subgroup.mem_inf.2 ⟨?_, C.mul_mem (C.mul_mem ha hg2) (C.inv_mem ha)⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have := Subgroup.mem_centralizer_iff.1 hg1 (a⁻¹ * y * a) rfl
    calc y * (a * g.1 * a⁻¹) = a * ((a⁻¹ * y * a) * g.1) * a⁻¹ := by group
      _ = a * (g.1 * (a⁻¹ * y * a)) * a⁻¹ := by rw [this]
      _ = a * g.1 * a⁻¹ * y := by group
  · intro g1 g2 h
    apply Subtype.ext
    have := congrArg Subtype.val h
    simpa using this

end CFSG.LeanEval.Ore.M3B
