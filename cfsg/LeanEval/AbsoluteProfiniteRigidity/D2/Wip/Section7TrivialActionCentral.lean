module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionNormalRank
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CentralTorsionFreeTransfer
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7TorsionFreeConjugationRank

@[expose] public section

open Group

namespace Submission.Section7TrivialActionCentral

open Submission.Section7BettiHomology
open Submission.Section7SisterIntersectionNormalRank
open Submission.Section7TorsionFreeConjugationRank

noncomputable section

theorem tau_conj
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (g : G) (c : C) :
    torsionFreeAbelianizationHom
        ((MulAut.conjNormal g : MulAut C) c) =
      torsionFreeConjugationAction C g
        (torsionFreeAbelianizationHom c) := by
  rfl

theorem quotient_image_central_of_trivial_action
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (htrivial : ∀ g : G, torsionFreeConjugationAction C g = 1) :
    let D := ambientTorsionFreeKernel C
    letI : D.Normal := ambientTorsionFreeKernel_normal C
    let pi : G →* G ⧸ D := QuotientGroup.mk' D
    Subgroup.map pi C ≤ Subgroup.center (G ⧸ D) := by
  dsimp only
  let D : Subgroup G := ambientTorsionFreeKernel C
  have hDnormal : D.Normal := ambientTorsionFreeKernel_normal C
  letI : D.Normal := hDnormal
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  rintro _ ⟨c, hc, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D x
  let cC : C := ⟨c, hc⟩
  let tau : C →* Multiplicative (TorsionFreeIntegralHomology C) :=
    torsionFreeAbelianizationHom
  have htau :
      tau ((MulAut.conjNormal g : MulAut C) cC) = tau cC := by
    calc
      tau ((MulAut.conjNormal g : MulAut C) cC) =
          torsionFreeConjugationAction C g (tau cC) :=
        tau_conj C g cC
      _ = tau cC := by rw [htrivial g]; rfl
  have hdiff :
      (g * c * g⁻¹) / c ∈ D := by
    let k : C := (MulAut.conjNormal g : MulAut C) cC * cC⁻¹
    have hk : k ∈ tau.ker := by
      change tau k = 1
      dsimp only [k]
      rw [map_mul, map_inv, htau]
      simp
    refine ⟨k, hk, ?_⟩
    dsimp only [k, cC]
    change g * c * g⁻¹ * c⁻¹ = g * c * g⁻¹ / c
    rw [div_eq_mul_inv]
  have hconj : pi (g * c * g⁻¹) = pi c := by
    apply (QuotientGroup.eq_iff_div_mem).2
    exact hdiff
  calc
    pi g * pi c = (pi g * pi c * (pi g)⁻¹) * pi g := by group
    _ = pi (g * c * g⁻¹) * pi g := by simp only [map_mul, map_inv]
    _ = pi c * pi g := by rw [hconj]

theorem nontrivial_torsionFree_conjugation_of_exceptional
    {G : Type*} [Group G] [Group.FG G]
    (C : Subgroup G) [C.Normal] [C.FiniteIndex]
    (q : TorsionFreeIntegralHomology C) (hq : q ≠ 0)
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    ¬ ∀ g : G, torsionFreeConjugationAction C g = 1 := by
  intro htrivial
  let Q := TorsionFreeIntegralHomology C
  let tau : C →* Multiplicative Q :=
    torsionFreeAbelianizationHom
  let K0 : Subgroup C := tau.ker
  let D : Subgroup G := ambientTorsionFreeKernel C
  have hDnormal : D.Normal := ambientTorsionFreeKernel_normal C
  letI : D.Normal := hDnormal
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  let f : C →* G ⧸ D := pi.comp C.subtype
  let P : Subgroup (G ⧸ D) := f.range
  have hker : f.ker = K0 := by
    ext c
    change pi (c : G) = 1 ↔ tau c = 1
    change (c : G) ∈ pi.ker ↔ c ∈ tau.ker
    rw [QuotientGroup.ker_mk']
    change (c : G) ∈ D ↔ c ∈ K0
    constructor
    · rintro ⟨k, hk, hkc⟩
      have heq : k = c := by
        apply Subtype.ext
        exact hkc
      change tau k = 1 at hk
      change tau c = 1
      simpa only [heq] using hk
    · intro hc
      exact ⟨c, hc, rfl⟩
  let eker : C ⧸ f.ker ≃* C ⧸ K0 :=
    QuotientGroup.quotientMulEquivOfEq hker
  let eP : P ≃* Multiplicative Q :=
    (QuotientGroup.quotientKerEquivRange f).symm.trans
      (eker.trans
        (QuotientGroup.quotientKerEquivOfSurjective tau
          torsionFreeAbelianizationHom_surjective))
  have hrange : P = Subgroup.map pi C := by
    apply le_antisymm
    · rintro y ⟨c, rfl⟩
      exact ⟨c, c.2, rfl⟩
    · rintro y ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have hPindex : P.index ∣ C.index := by
    rw [hrange]
    exact Subgroup.index_map_dvd C
      (QuotientGroup.mk'_surjective D)
  have hPindex0 : P.index ≠ 0 := by
    intro hzero
    have : C.index = 0 :=
      Nat.eq_zero_of_zero_dvd (hzero ▸ hPindex)
    exact Subgroup.FiniteIndex.index_ne_zero this
  letI : P.FiniteIndex := Subgroup.finiteIndex_iff.mpr hPindex0
  have hQInfinite : Infinite Q := by
    letI : IsAddTorsionFree Q := inferInstance
    apply Infinite.of_injective (f := fun n : ℤ ↦ n • q)
    intro a b hab
    have hab' : a • q = b • q := by
      simpa only using hab
    have hzero : (a - b) • q = 0 := by
      rw [sub_smul, hab', sub_self]
    have habzero : a - b = 0 :=
      (IsAddTorsionFree.zsmul_eq_zero_iff_left hq).mp hzero
    exact sub_eq_zero.mp habzero
  letI : Infinite Q := hQInfinite
  have hMQInfinite : Infinite (Multiplicative Q) :=
    Infinite.of_injective Multiplicative.ofAdd
      Multiplicative.ofAdd.injective
  letI : Infinite (Multiplicative Q) := hMQInfinite
  have hPInfinite : Infinite P :=
    Infinite.of_injective eP.symm eP.symm.injective
  letI : Infinite P := hPInfinite
  letI : IsAddTorsionFree Q := inferInstance
  letI : IsMulTorsionFree (Multiplicative Q) := inferInstance
  letI : IsMulTorsionFree P :=
    Function.Injective.isMulTorsionFree eP.toMonoidHom eP.injective
  have hPcentral : P ≤ Subgroup.center (G ⧸ D) := by
    rw [hrange]
    exact quotient_image_central_of_trivial_action C htrivial
  have habInfinite : Infinite (Abelianization (G ⧸ D)) :=
    Submission.Section7CentralTorsionFreeTransfer.abelianization_infinite_of_infinite_torsionFree_central_finiteIndex
      P hPcentral
  have hexceptionalQuotient :
      Subsingleton (Abelianization (G ⧸ D)) ∨
        Nat.card (Abelianization (G ⧸ D)) = 3 :=
    exceptional_abelianization_quotient D hexceptional
  rcases hexceptionalQuotient with hsubsingleton | hcardthree
  · exact (not_finite_iff_infinite.mpr habInfinite) inferInstance
  · letI : Infinite (Abelianization (G ⧸ D)) := habInfinite
    have hcardzero : Nat.card (Abelianization (G ⧸ D)) = 0 :=
      Nat.card_eq_zero_of_infinite
    omega

end

end Submission.Section7TrivialActionCentral

