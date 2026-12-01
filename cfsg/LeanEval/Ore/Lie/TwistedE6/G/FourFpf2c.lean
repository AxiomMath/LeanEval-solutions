module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpf2b

/-!
# ²E₆(4), node 0: `su6Hom f` commutes with the layer-2 group `RFil (levelWs0 s) 2` (`s = ±1`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem su6Hom_comm_level2 (f : SU6 θ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ x ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2, su6Hom θ f * x = x * su6Hom θ f := by
  have hle : Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2 ≤
      Subgroup.centralizer ({su6Hom θ f} : Set (fixedGroup k θ)) := by
    refine iSup₂_le fun β hβ x hx => ?_
    obtain ⟨hβr, hm⟩ := hβ
    have hroot : IsRoot .F4 β := (mem_roots_iff k θ).1 hβr
    have hab := level_abs_le0 hroot
    have hl2 : β (nf 0) = 2 ∨ β (nf 0) = -2 := by
      rw [levelWs00_apply] at hm
      rw [abs_le] at hab
      rcases hs with rfl | rfl <;> omega
    obtain ⟨α, hα, hp⟩ := exists_proj_eq hroot
    have hαl : α (nd 1) = 2 ∨ α (nd 1) = -2 := by
      have := proj_nf0 α
      rw [hp] at this
      rw [← this]; exact hl2
    have hρl : (TwistedE6.rho α) (nd 1) = 2 ∨ (TwistedE6.rho α) (nd 1) = -2 := by
      have := proj_nf0 (TwistedE6.rho α)
      rw [proj_rho, hp] at this
      rw [← this]; exact hl2
    have hx' := (mem_twistedRootGroup_iff θ hα hp x).1 hx
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, su6Hom_val]
    have key : (e6Data_valid.rootGroup k α ⊔ e6Data_valid.rootGroup k (TwistedE6.rho α)) ≤
        Subgroup.centralizer ({su6phi k (f : SL(6, k))} : Set (e6Data_valid.minGroup k)) := by
      refine sup_le (fun y hy => ?_) (fun y hy => ?_)
      · obtain ⟨c, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hy
        rw [Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.1 hz]
        exact su6phi_comm_level2 hα hαl c _
      · obtain ⟨c, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hy
        rw [Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.1 hz]
        exact su6phi_comm_level2 (TwistedE6.isRoot_rho hα) hρl c _
    exact Subgroup.mem_centralizer_iff.1 (key hx') _ rfl
  intro x hx
  exact Subgroup.mem_centralizer_iff.1 (hle hx) _ rfl

/-- **Layer 2 for `z^m * su6Hom f` and `z^m * (su6Hom f)⁻¹`** (`3 ∤ m`, `s = ±1`). -/
theorem su6_layer2 (hθ : ∀ c, θ (θ c) = c) (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν)
    (hν1 : ν ≠ 1) (hν2 : ν ^ 2 ≠ 1) (hν3 : ν ^ 3 = 1) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) (f : SU6 θ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) :
    (∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2,
      (z ^ m * su6Hom θ f) * y * (z ^ m * su6Hom θ f)⁻¹ * y⁻¹ ∈
        Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3) ∧
    (∀ y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 2,
      (z ^ m * (su6Hom θ f)⁻¹) * y * (z ^ m * (su6Hom θ f)⁻¹)⁻¹ * y⁻¹ ∈
        Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3 →
      y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ s) 3) := by
  have hc := su6Hom_comm_level2 f s hs
  refine ⟨zF_layer2 hθ ν hν hν1 hν2 hν3 z hz s _ hc m hm, zF_layer2 hθ ν hν hν1 hν2 hν3 z hz s _ ?_ m hm⟩
  intro x hx
  have := hc x hx
  calc (su6Hom θ f)⁻¹ * x = (su6Hom θ f)⁻¹ * (x * su6Hom θ f) * (su6Hom θ f)⁻¹ := by group
    _ = (su6Hom θ f)⁻¹ * (su6Hom θ f * x) * (su6Hom θ f)⁻¹ := by rw [this]
    _ = x * (su6Hom θ f)⁻¹ := by group

end CFSG.LeanEval.Ore.TwistedE6Core
