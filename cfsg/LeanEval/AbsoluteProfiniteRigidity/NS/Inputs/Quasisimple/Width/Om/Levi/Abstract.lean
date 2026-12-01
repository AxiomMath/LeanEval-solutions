module

public import CFSG.LieType.SeitzGeneration.OrthNonsplitTools
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.RankThree.PartOne.S11d.OrthDicksonOmega
public import CFSG.RankThree.Classical.SteinbergBJOrthogonalHighWitt
public import CFSG.ClassicalGroups.Orthogonal.RootGroupStabilizerFour
public import CFSG.ClassicalGroups.Orthogonal.Perfect
public import CFSG.ClassicalGroups.Orthogonal.Restrict
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic

import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# The Levi lemma (abstract form) (node `wOm-levi`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om.Levi

open Module QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.LieType.SeitzGeneration
  CFSG.LieType.SeitzGeneration.OrthNS

open CFSG.RankThree.PartOne.KCOrthogonal CFSG.LieType.SeitzGeneration.OrthBlk
  CFSG.RankThree.OrthogonalInvolutions

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

theorem levi_apply_mem {U : Submodule K V} (hQ : (polarBilin Q).Nondegenerate)
    (hU : PolarNondegOn Q U) {g : V ≃ₗ[K] V}
    (hgO : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (hfix : ∀ r ∈ perp Q U, g r = r)
    {u : V} (hu : u ∈ U) : g u ∈ U := by
  obtain ⟨u', hu', r', hr', hdec⟩ := Submodule.mem_sup.mp
    (((isCompl_perp hU).sup_eq_top ▸ Submodule.mem_top) : g u ∈ U ⊔ perp Q U)
  have hr0 : r' = 0 := by
    refine polarNondegOn_perp hQ hU r' hr' fun p hp => ?_
    have h1 : polar Q (g u) p = 0 := by
      have := polar_map_of_mem hgO u p
      rw [hfix p hp] at this
      rw [this]
      exact mem_perp.mp hp u hu
    rw [← hdec, polar_add_left, mem_perp.mp hp u' hu', zero_add] at h1
    exact h1
  rw [← hdec, hr0, add_zero]
  exact hu'

theorem levi_exists_restrict {U : Submodule K V} (hQ : (polarBilin Q).Nondegenerate)
    (hU : PolarNondegOn Q U) {g : V ≃ₗ[K] V}
    (hgO : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (hfix : ∀ r ∈ perp Q U, g r = r) :
    ∃ a : U ≃ₗ[K] U, a ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype) ∧
      OrthNS.extU hU a = g := by
  have h1 : ∀ u ∈ U, g u ∈ U := fun u hu => levi_apply_mem hQ hU hgO hfix hu
  have hgO' : g.symm ∈ TauCeti.QuadraticMap.orthogonalGroup Q := inv_mem hgO
  have hfix' : ∀ r ∈ perp Q U, g.symm r = r := fun r hr => by
    rw [LinearEquiv.symm_apply_eq]; exact (hfix r hr).symm
  have h2 : ∀ u ∈ U, g.symm u ∈ U := fun u hu => levi_apply_mem hQ hU hgO' hfix' hu
  refine ⟨restrictEquiv U g h1 h2, ?_, OrthNS.extU_eq_of_agree hU (fun u => rfl) hfix⟩
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  intro u
  show Q (g u) = Q u
  exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp hgO u


theorem levi_extU_mem_orthogonalGroup {U : Submodule K V} (hU : PolarNondegOn Q U)
    {a : U ≃ₗ[K] U} (ha : a ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype)) :
    OrthNS.extU hU a ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  intro v
  obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.mp
    (((isCompl_perp hU).sup_eq_top ▸ Submodule.mem_top) : v ∈ U ⊔ perp Q U)
  rw [map_add, OrthNS.extU_apply_mem hU a hu, OrthNS.extU_apply_perp hU a hr,
    QuadraticMap.map_add (⇑Q) (a ⟨u, hu⟩ : V) r, QuadraticMap.map_add (⇑Q) u r,
    mem_perp.mp hr _ (a ⟨u, hu⟩).2, mem_perp.mp hr u hu]
  have := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp ha ⟨u, hu⟩
  simp only [QuadraticMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]

/-- Extension by the identity, as a homomorphism of orthogonal groups. -/
@[expose] noncomputable def leviExt {U : Submodule K V} (hU : PolarNondegOn Q U) :
    TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype) →*
      TauCeti.QuadraticMap.orthogonalGroup Q :=
  ((OrthNS.extU hU).comp (TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype)).subtype).codRestrict _
    (fun a => levi_extU_mem_orthogonalGroup hU a.2)

theorem coe_leviExt {U : Submodule K V} (hU : PolarNondegOn Q U)
    (a : TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype)) :
    ((leviExt hU a : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) =
      OrthNS.extU hU (a : U ≃ₗ[K] U) := rfl

theorem levi_extU_reflect {U : Submodule K V} (hU : PolarNondegOn Q U) (u : U)
    (hu : Q (u : V) ≠ 0) :
    OrthNS.extU hU (reflect (Q.comp U.subtype) u) = reflect Q (u : V) := by
  refine OrthNS.extU_eq_of_agree hU (fun w => ?_) (fun r hr => ?_)
  · have hu' : (Q.comp U.subtype) u ≠ 0 := hu
    rw [reflect_apply hu', reflect_apply hu]
    simp [polar_comp_subtype']
  · exact reflect_apply_of_polar_eq_zero (mem_perp.mp hr _ u.2)


/-- Three orthogonal hyperbolic pairs from a 3-dimensional totally singular subspace of `U`,
for the restricted form on `U`. -/
theorem levi_three_pairs_restrict {U T : Submodule K V} (hU : PolarNondegOn Q U) (hTU : T ≤ U)
    (hT3 : finrank K T = 3) (hTs : ∀ x ∈ T, Q x = 0) :
    ∃ T' : Submodule K U, finrank K T' = 3 ∧ ∀ x ∈ T', (Q.comp U.subtype) x = 0 := by
  refine ⟨T.comap U.subtype, ?_, fun x hx => hTs x hx⟩
  rw [← hT3]
  exact (Submodule.comapSubtypeEquivOfLe hTU).finrank_eq

theorem levi_odd [Finite K] (h2 : (2 : K) ≠ 0) (hQ : (polarBilin Q).Nondegenerate)
    {U T : Submodule K V} (hU : PolarNondegOn Q U) (hTU : T ≤ U)
    (hT3 : finrank K T = 3) (hTs : ∀ x ∈ T, Q x = 0)
    {a : U ≃ₗ[K] U} (ha : a ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype))
    (hE : OrthNS.extU hU a ∈ elementaryGroup Q) : a ∈ elementaryGroup (Q.comp U.subtype) := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  have : NeZero (2 : K) := ⟨h2⟩
  have hQU : (polarBilin (Q.comp U.subtype)).Nondegenerate := by
    rw [polarBilin_comp_subtype]
    exact nondegenerate_polarBilin_restrict hU
  obtain ⟨T', hT'3, hT's⟩ := levi_three_pairs_restrict hU hTU hT3 hTs
  obtain ⟨P₁, P₂, P₃, h12, h13, h23⟩ := exists_three_hypPairs hQ (T := T) hT3.ge hTs
  obtain ⟨R₁, R₂, R₃, g12, g13, g23⟩ := exists_three_hypPairs hQU (T := T') hT'3.ge hT's
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  have hQU' : (Q.comp U.subtype).Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQU
  have key : (CFSG.ClassicalInvolution.detSpinorNorm hQ').comp (leviExt hU) =
      CFSG.ClassicalInvolution.detSpinorNorm hQU' := by
    refine TauCeti.QuadraticMap.orthogonalGroup_hom_ext _ hQU' fun u hu => ?_
    have hQu : Q (u : V) ≠ 0 := (isUnit_of_invertible ((Q.comp U.subtype) u)).ne_zero
    letI : Invertible (Q (u : V)) := invertibleOfNonzero hQu
    have hext : leviExt hU (TauCeti.QuadraticMap.reflectionOrthogonal (Q.comp U.subtype) u) =
        TauCeti.QuadraticMap.reflectionOrthogonal Q (u : V) := by
      apply Subtype.ext
      rw [coe_leviExt, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
        TauCeti.QuadraticMap.coe_reflectionOrthogonal, ← reflect_eq_reflection,
        ← reflect_eq_reflection]
      exact levi_extU_reflect hU u hQu
    rw [MonoidHom.comp_apply, hext, CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal,
      CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
    have : unitOfInvertible (Q (u : V)) = unitOfInvertible ((Q.comp U.subtype) u) := Units.ext rfl
    rw [this]
  have h1 := ((CFSG.ClassicalInvolution.orthogonalGroup_index_four hQ h12 h13 h23).2
    ⟨_, levi_extU_mem_orthogonalGroup hU ha⟩).mp hE
  have h2' := ((CFSG.ClassicalInvolution.orthogonalGroup_index_four hQU g12 g13 g23).2 ⟨a, ha⟩).mpr
  apply h2'
  rw [← DFunLike.congr_fun key ⟨a, ha⟩]
  exact h1


theorem commSpace_extU {U : Submodule K V} (hU : PolarNondegOn Q U) (a : U ≃ₗ[K] U) :
    commSpace (OrthNS.extU hU a) = (commSpace a).map U.subtype := by
  ext x
  rw [Submodule.mem_map, mem_commSpace]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.mp
      (((isCompl_perp hU).sup_eq_top ▸ Submodule.mem_top) : v ∈ U ⊔ perp Q U)
    refine ⟨a ⟨u, hu⟩ - ⟨u, hu⟩, mem_commSpace.mpr ⟨_, rfl⟩, ?_⟩
    rw [map_add, OrthNS.extU_apply_mem hU a hu, OrthNS.extU_apply_perp hU a hr]
    simp
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, rfl⟩ := mem_commSpace.mp hy
    refine ⟨w, ?_⟩
    rw [OrthNS.extU_apply_mem hU a w.2]
    simp

theorem finrank_commSpace_extU {U : Submodule K V} (hU : PolarNondegOn Q U) (a : U ≃ₗ[K] U) :
    finrank K (commSpace (OrthNS.extU hU a)) = finrank K (commSpace a) := by
  rw [commSpace_extU, Submodule.finrank_map_subtype_eq]

theorem levi_even [Finite K] [CharP K 2] (hQ : (polarBilin Q).Nondegenerate)
    {U T : Submodule K V} (hU : PolarNondegOn Q U) (hTU : T ≤ U)
    (hT3 : finrank K T = 3) (hTs : ∀ x ∈ T, Q x = 0)
    {a : U ≃ₗ[K] U} (ha : a ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype))
    (hE : OrthNS.extU hU a ∈ elementaryGroup Q) : a ∈ elementaryGroup (Q.comp U.subtype) := by
  have hQU : (polarBilin (Q.comp U.subtype)).Nondegenerate := by
    rw [polarBilin_comp_subtype]
    exact nondegenerate_polarBilin_restrict hU
  obtain ⟨T', hT'3, hT's⟩ := levi_three_pairs_restrict hU hTU hT3 hTs
  have hom : OrthNS.extU hU a ∈ omegaGroup Q hQ := elementaryGroup_le_omegaGroup hQ hE
  have heven := (mem_omegaGroup.mp hom).2
  have haΩ : a ∈ omegaGroup (Q.comp U.subtype) hQU :=
    mem_omegaGroup.mpr ⟨ha, by rwa [finrank_commSpace_extU] at heven⟩
  have h1 := CFSG.RankThree.PartOne.FieldFix.omegaGroup_le_orthDerived hQU
    ⟨T', hT'3, hT's⟩ haΩ
  rw [(CFSG.RankThree.Classical.orthDerived_eq_and_le_closure hQU ⟨T', hT'3, hT's⟩).1] at h1
  exact h1


theorem levi_mem_elementary [Finite K] (hQ : (polarBilin Q).Nondegenerate)
    {U T : Submodule K V} (hU : PolarNondegOn Q U) (hTU : T ≤ U)
    (hT3 : finrank K T = 3) (hTs : ∀ x ∈ T, Q x = 0)
    {a : U ≃ₗ[K] U} (ha : a ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.comp U.subtype))
    (hE : OrthNS.extU hU a ∈ elementaryGroup Q) : a ∈ elementaryGroup (Q.comp U.subtype) := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
    exact levi_even hQ hU hTU hT3 hTs ha hE
  · exact levi_odd h2 hQ hU hTU hT3 hTs ha hE

/-- **Levi lemma + finite perfect group**: an element of `Ω(V)` fixing `U^⊥` pointwise is a
product of `|Ω(U)|` commutators of `Ω(V)`. -/
theorem levi_width [Finite K] (hQ : (polarBilin Q).Nondegenerate)
    {U T : Submodule K V} (hU : PolarNondegOn Q U) (hTU : T ≤ U)
    (hT3 : finrank K T = 3) (hTs : ∀ x ∈ T, Q x = 0)
    {g : V ≃ₗ[K] V} (hg : g ∈ elementaryGroup Q) (hfix : ∀ r ∈ perp Q U, g r = r) :
    IsCommProd (Nat.card (elementaryGroup (Q.comp U.subtype))) (⟨g, hg⟩ : elementaryGroup Q) := by
  obtain ⟨a, haO, hga⟩ := levi_exists_restrict hQ hU (elementaryGroup_le_orthogonalGroup Q hg) hfix
  have ha := levi_mem_elementary hQ hU hTU hT3 hTs haO (hga ▸ hg)
  have hQU : (polarBilin (Q.comp U.subtype)).Nondegenerate := by
    rw [polarBilin_comp_subtype]
    exact nondegenerate_polarBilin_restrict hU
  obtain ⟨T', hT'3, hT's⟩ := levi_three_pairs_restrict hU hTU hT3 hTs
  obtain ⟨R₁, R₂, R₃, g12, g13, g23⟩ := exists_three_hypPairs hQU (T := T') hT'3.ge hT's
  have hperf := commutator_elementaryGroup_eq_top g12 g13 g23 hQU
  have : Finite (U ≃ₗ[K] U) := by
    have : Finite U := Module.finite_of_finite K
    exact Finite.of_injective (fun g : U ≃ₗ[K] U => g.toEquiv)
      (fun g h hgh => LinearEquiv.ext fun x => by simpa using congrArg (fun e : U ≃ U => e x) hgh)
  have hw := CommWidthLE.of_perfect hperf (⟨a, ha⟩ : elementaryGroup (Q.comp U.subtype))
  let Φ : elementaryGroup (Q.comp U.subtype) →* elementaryGroup Q :=
    ((OrthNS.extU hU).comp (elementaryGroup (Q.comp U.subtype)).subtype).codRestrict _
      (fun x => eichlerGroupOn_le_elementaryGroup U (OrthNS.extU_mem_eichlerGroupOn hU x.2))
  have e : (⟨g, hg⟩ : elementaryGroup Q) = Φ ⟨a, ha⟩ := Subtype.ext hga.symm
  rw [e]
  exact IsCommProd.map Φ hw

end NikolovSegal.Quasisimple.Width.Om.Levi
