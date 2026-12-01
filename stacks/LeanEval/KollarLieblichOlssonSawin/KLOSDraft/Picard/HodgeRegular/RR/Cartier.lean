module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.RingLoc
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import StacksFrontier.AlgebraicGeometry.Divisors.IntegralLocallyPrincipal
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic

set_option maxSynthPendingDepth 3

/-!
# Integral curves on a regular surface are effective Cartier divisors
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HodgeRR

theorem coheight_eq_one_of_height_eq_one {Y : Scheme.{u}} [IsIntegral Y]
    (hdim : topologicalKrullDim Y = 2) {z : Y} (hz : Order.height z = 1) :
    Order.coheight z = 1 := by
  have hk : Order.krullDim Y = 2 := by
    rw [Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim, hdim]
  have hsum : ((Order.height z + Order.coheight z : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim Y := by
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.2 (le_iSup (fun a : Y => Order.height a + Order.coheight a) z)
  rw [hk, hz] at hsum
  have h2 : (1 + Order.coheight z : ℕ∞) ≤ 2 := by
    rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at hsum
    exact WithBot.coe_le_coe.1 hsum
  have h1 : Order.coheight z ≤ 1 := by
    generalize Order.coheight z = c at h2 ⊢
    induction c using ENat.recTopCoe with
    | top => simp at h2
    | coe n => norm_cast at h2 ⊢; omega
  have h0 : Order.coheight z ≠ 0 := by
    intro h
    have hmax : IsMax z := Order.coheight_eq_zero.1 h
    have haη : ∀ a : Y, a ≤ genericPoint Y := fun a =>
      Scheme.le_iff_specializes.2 (genericPoint_specializes a)
    have hηz : genericPoint Y ≤ z := hmax (haη z)
    have hle : (2 : WithBot ℕ∞) ≤ ((Order.height z : ℕ∞) : WithBot ℕ∞) := by
      rw [← hk, Order.krullDim_eq_iSup_height_of_nonempty]
      exact WithBot.coe_le_coe.2 (iSup_le fun a => Order.height_mono ((haη a).trans hηz))
    rw [hz] at hle
    have : (2 : ℕ∞) ≤ 1 := by
      rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at hle
      exact WithBot.coe_le_coe.1 hle
    exact absurd this (by decide)
  exact le_antisymm h1 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0))


section IntegralComponent

variable {Y : Scheme.{u}} [IsIntegral Y]

theorem integralComponentAt_ne_bot {z : Y} (hz : Order.coheight z = 1) :
    Stacks.Chow.integralComponentAt z ≠ ⊥ := by
  intro h
  have hs := Stacks.Chow.coe_support_integralComponentAt z
  rw [h, Scheme.IdealSheafData.support_bot] at hs
  have hall : ∀ b : Y, b ≤ z := fun b => by
    have : b ∈ closure ({z} : Set Y) := by rw [← hs]; simp
    exact Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 this)
  have hmax : IsMax z := fun b _ => hall b
  rw [Order.coheight_eq_zero.2 hmax] at hz
  exact absurd hz (by decide)

theorem isLocallyPrincipal_integralComponentAt (hreg : AlgebraicGeometry.IsRegular Y) {z : Y}
    (hz : Order.coheight z = 1) :
    Stacks.Divisors.IsLocallyPrincipal (Stacks.Chow.integralComponentAt z) := by
  intro x
  by_cases hx : x ∈ closure ({z} : Set Y)
  · obtain ⟨U, hxU, hA⟩ := hreg x
    have hU : IsAffineOpen U.1 := U.2
    haveI : IsRegularRing Γ(Y, U.1) := hA
    haveI : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    haveI : IsDomain Γ(Y, U.1) := inferInstance
    have hzx : z ⤳ x := specializes_iff_mem_closure.2 hx
    have hzU : z ∈ U.1 := hzx.mem_open U.1.isOpen hxU
    set px := hU.primeIdealOf ⟨x, hxU⟩ with hpx
    set pz := hU.primeIdealOf ⟨z, hzU⟩ with hpz
    have hspec : pz ⤳ px := by
      have h0 := hzx
      have e1 : hU.fromSpec pz = z := hU.fromSpec_primeIdealOf ⟨z, hzU⟩
      have e2 : hU.fromSpec px = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
      rw [← e1, ← e2] at h0
      exact (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff).1 h0
    have hq : pz.asIdeal ≤ px.asIdeal := (PrimeSpectrum.le_iff_specializes pz px).2 hspec
    -- the height of `pz` is one
    have hht : pz.asIdeal.height = 1 := by
      letI : Algebra Γ(Y, U.1) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzU⟩
      haveI : IsLocalization.AtPrime (Y.presheaf.stalk z) pz.asIdeal :=
        hU.isLocalization_stalk ⟨z, hzU⟩
      have h0 := IsLocalization.AtPrime.ringKrullDim_eq_height pz.asIdeal (Y.presheaf.stalk z)
      rw [ringKrullDim_stalk_eq_coheight, hz] at h0
      exact (WithBot.coe_injective h0).symm
    -- `A_𝔭` is a UFD
    haveI : IsRegularLocalRing (Localization.AtPrime px.asIdeal) :=
      IsRegularRing.isRegularLocalRing_localization px.asIdeal
    haveI : UniqueFactorizationMonoid (Localization.AtPrime px.asIdeal) :=
      IsRegularLocalRing.uniqueFactorizationMonoid _
    obtain ⟨h, hh, g, hg, hc'⟩ := exists_mul_mem_span_of_height_one pz.asIdeal px.asIdeal hq hht
      (Localization.AtPrime px.asIdeal)
    -- the ideal of the curve on `U` is `pz`
    have hI : (Stacks.Chow.integralComponentAt z).ideal U = pz.asIdeal := by
      unfold Stacks.Chow.integralComponentAt
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      have e1 : hU.fromSpec pz = z := hU.fromSpec_primeIdealOf ⟨z, hzU⟩
      let F : PrimeSpectrum Γ(Y, U.1) → Y := fun p => hU.fromSpec p
      have hF : IsOpenMap F := hU.fromSpec.isOpenEmbedding.isOpenMap
      have hFc : Continuous F := hU.fromSpec.continuous
      have hpre : F ⁻¹' (closure ({z} : Set Y)) = closure ({pz} : Set (PrimeSpectrum Γ(Y, U.1))) := by
        rw [hF.preimage_closure_eq_closure_preimage hFc]
        congr 1
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [← e1]
        exact hU.fromSpec.isOpenEmbedding.injective.eq_iff
      have key : PrimeSpectrum.vanishingIdeal (F ⁻¹' (closure ({z} : Set Y))) = pz.asIdeal := by
        rw [hpre, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]
      exact key
    -- the basic open `D(h)`
    have hVU : (Y.affineBasicOpen h : Y.Opens) ≤ U.1 := Y.affineBasicOpen_le h
    have hxV : x ∈ (Y.affineBasicOpen h : Y.Opens) := by
      have e2 : hU.fromSpec px = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
      have : px ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen h := by
        rw [hU.fromSpec_preimage_basicOpen]; exact hh
      rw [← e2]; exact this
    refine ⟨Y.affineBasicOpen h, hxV, ?_⟩
    rw [← Scheme.IdealSheafData.map_ideal _ (U := Y.affineBasicOpen h) (V := U) hVU, hI]
    let res := (Y.presheaf.map (homOfLE hVU).op).hom
    letI : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen h) := res.toAlgebra
    haveI : IsLocalization.Away h Γ(Y, Y.basicOpen h) :=
      hU.isLocalization_of_eq_basicOpen h (homOfLE hVU) rfl
    have hunit : IsUnit (res h) := IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Y.basicOpen h)) h
    refine ⟨res g, le_antisymm ?_ ?_⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hc' c hc)
      obtain ⟨u, hu⟩ := hunit
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨↑u⁻¹ * res r, ?_⟩
      have h1 : res r * res g = res h * res c := by rw [← map_mul, ← map_mul, hr]
      calc ↑u⁻¹ * res r * res g = ↑u⁻¹ * (res r * res g) := mul_assoc ..
        _ = ↑u⁻¹ * (res h * res c) := by rw [h1]
        _ = res c := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ hg
  · have hx' : x ∉ (Stacks.Chow.integralComponentAt z).supportSet := by
      intro h
      apply hx
      have := Stacks.Chow.coe_support_integralComponentAt z
      rw [← this]
      exact h
    obtain ⟨V, hxV, htop⟩ :=
      Stacks.CartierAffineLocalConverse.exists_affineOpen_ideal_eq_top _ hx'
    exact ⟨V, hxV, ⟨1, by rw [htop]; simp⟩⟩

end IntegralComponent

end KLOS.HodgeRR
end
