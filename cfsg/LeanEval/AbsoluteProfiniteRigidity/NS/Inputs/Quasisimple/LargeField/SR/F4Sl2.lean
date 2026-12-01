module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Iface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2SL2
public import CFSG.LieType.Ree.LargeReeA1Pair
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SLTwo

/-!
# Node `F4-sl2`: the `SL₂(K)` inside `²F₄(2^{2a+1})`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.SectionRank.LargeRee
  CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem f4s_hom_ext {G : Type*} [Group G] {f g : SL2 K →* G}
    (hu : ∀ c, f (uSL c) = g (uSL c)) (hv : ∀ c, f (vSL c) = g (vSL c)) : f = g := by
  ext x
  obtain ⟨x1, c2, x3, c4, x5, rfl⟩ := sr_five x
  simp only [map_mul, hu, hv]

theorem f4s_sl2Field_uSL (σ : K ≃+* K) (c : K) : sl2Field σ (uSL c) = uSL (σ c) := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [sl2Field_apply]
  fin_cases i <;> fin_cases j <;> simp [coe_uSL]

theorem f4s_sl2Field_vSL (σ : K ≃+* K) (c : K) : sl2Field σ (vSL c) = vSL (σ c) := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [sl2Field_apply]
  fin_cases i <;> fin_cases j <;> simp [coe_vSL]

theorem f4_sl2_hom_pf (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    ∃ ι : SL2 K →* ReeTag.F4.reeGamma K a,
      (∀ (σ : K ≃+* K) (g : SL2 K),
        ι (sl2Field σ g) = ReeTag.F4.reeGammaFieldAut K a σ (ι g)) ∧ F4Fact a K 0 ι.range := by
  obtain ⟨ψ, -, hU, hL, -, -, hT, -⟩ := CFSG.SectionRank.LargeRee.exists_sl2_rankOne (K := K) (a := a) hK
  have hΓ : ReeTag.F4.reeGamma K a =
      (reeFixed ReeTag.F4 K a).map (adjointGroup ReeTag.F4.tag K).subtype :=
    ReeTag.reeGamma_eq_reeFixedGroup.trans (reeFixedGroup_eq_map_reeFixed ReeTag.F4 K a)
  have hmem : ∀ g : SL2 K, ((ψ g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) ∈
      ReeTag.F4.reeGamma K a := fun g => by
    rw [hΓ]; exact ⟨ψ g, (ψ g).2, rfl⟩
  let ι : SL2 K →* ReeTag.F4.reeGamma K a :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp) }
  have hι : ∀ g, ((ι g : ReeTag.F4.reeGamma K a) : ModGL ReeTag.F4.tag K) =
      ((ψ g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) := fun g => rfl
  have hιU : ∀ c, ((ι (uSL c) : ReeTag.F4.reeGamma K a) : ModGL ReeTag.F4.tag K) =
      xUnit ReeTag.F4.tag K ReeTag.largeReeI1 c * xUnit ReeTag.F4.tag K ReeTag.largeReeI4 (c ^ 2 ^ a) := fun c => by
    rw [hι]
    exact congrArg (fun z : adjointGroup ReeTag.F4.tag K => (z : ModGL ReeTag.F4.tag K)) (hU c)
  have hιL : ∀ c, ((ι (vSL c) : ReeTag.F4.reeGamma K a) : ModGL ReeTag.F4.tag K) =
      yUnit ReeTag.F4.tag K ReeTag.largeReeI1 c * yUnit ReeTag.F4.tag K ReeTag.largeReeI4 (c ^ 2 ^ a) := fun c => by
    rw [hι]
    exact congrArg (fun z : adjointGroup ReeTag.F4.tag K => (z : ModGL ReeTag.F4.tag K)) (hL c)
  have hA : ∀ g, ((ι g : ReeTag.F4.reeGamma K a) : ModGL ReeTag.F4.tag K) =
      ReeTag.largeReeA1Hom K a g := by
    have : (ReeTag.F4.reeGamma K a).subtype.comp ι = ReeTag.largeReeA1Hom K a :=
      f4s_hom_ext (fun c => by
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hιU, ReeTag.largeReeA1Hom_uSL])
        (fun c => by
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hιL, ReeTag.largeReeA1Hom_vSL])
    exact fun g => congrArg (· g) this
  refine ⟨ι, ?_, ?_, ?_, ?_⟩
  · intro σ g
    have : ι.comp (sl2Field σ).toMonoidHom =
        (ReeTag.F4.reeGammaFieldAut K a σ).toMonoidHom.comp ι := by
      refine f4s_hom_ext (fun c => ?_) (fun c => ?_)
      · refine Subtype.ext ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [f4s_sl2Field_uSL, ReeTag.coe_reeGammaFieldAut, hιU, hιU, map_mul,
          units_map_entrywiseHom_xUnit, units_map_entrywiseHom_xUnit, map_pow]
        rfl
      · refine Subtype.ext ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [f4s_sl2Field_vSL, ReeTag.coe_reeGammaFieldAut, hιL, hιL, map_mul,
          units_map_entrywiseHom_yUnit, units_map_entrywiseHom_yUnit, map_pow]
        rfl
    exact congrArg (· g) this
  · intro x hx
    have hx' : (x : ModGL ReeTag.F4.tag K) ∈
        (ReeTag.F4.reeFixedOrbitUnipotent K a ⟨0, by decide⟩ : Set (ModGL ReeTag.F4.tag K)) := hx
    rw [ReeTag.coe_reeFixedOrbitUnipotent_zero hK] at hx'
    obtain ⟨c, hc⟩ := hx'

    exact ⟨uSL c, Subtype.ext ((hιU c).trans hc)⟩
  · intro x hx
    refine ⟨WSL, Subtype.ext ?_⟩
    rw [hA, ReeTag.largeReeA1Hom_WSL, hx]
    exact (ReeTag.canonicalRep_F4_fixedOrbitElement_zero).symm
  · intro b x hx
    refine ⟨sl2Diag b, Subtype.ext ?_⟩
    rw [hι, hx]
    exact congrArg (fun z : adjointGroup ReeTag.F4.tag K => (z : ModGL ReeTag.F4.tag K)) (hT b)

end NikolovSegal.Quasisimple.LargeField.SR
