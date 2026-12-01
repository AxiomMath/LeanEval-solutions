module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes
public import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay

set_option maxSynthPendingDepth 3

/-!
# Two components through a regular point force a tangent section

At a regular point `x`, if the germ of `s` is not in `𝔪ₓ² Lₓ`, then `Z(s)` has a single irreducible
component through `x` (`R/(a)` is regular, hence a domain).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing Stacks.Ample

universe u

namespace KLOS.Ji.SReg

variable {X : Scheme.{u}} {L : X.Modules}
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

open scoped Stacks.ModuleStalk

/-- If the frame coordinate lies in `𝔪²` then the germ lies in `𝔪² Lₓ`. -/
theorem germ_mem_maxSq_of_coord {x : X} (F : KLOS.Bertini.S16.Frame L x) (s : Γ(L, ⊤))
    (h : F.coord s ∈ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    (L.presheaf.Γgerm x).hom s ∈ maxSqSmul L x := by
  obtain ⟨b, hb⟩ := (F.ψ_bijective F.U.1 le_rfl).2 1
  set sU := L.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op s with hsU
  have h1 : sU = (F.ψ F.U.1 le_rfl sU) • b := by
    apply (F.ψ_bijective F.U.1 le_rfl).1
    rw [LinearMap.map_smul, hb, smul_eq_mul, mul_one]
  have h2 : (L.presheaf.Γgerm x).hom s = (L.presheaf.germ F.U.1 x F.hy).hom sU :=
    (TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE (le_top : F.U.1 ≤ ⊤)) x F.hy s).symm
  rw [h2, h1, Stacks.ModuleStalk.germ_smul]
  exact Submodule.smul_mem_smul h trivial

/-- A maximal irreducible subset of the support has a generic point which is a component generic
point through any of its points. -/
theorem exists_componentGenericPoint {Z : X.IdealSheafData} {C : Set X} {x : X}
    (hC : Maximal (fun S : Set X => S ⊆ (Z.support : Set X) ∧ IsIrreducible S) C) (hx : x ∈ C) :
    ∃ η, closure {η} = C ∧ η ∈ Stacks.Chow.componentGenericPointsThrough Z x := by
  have hcl : IsClosed C := by
    have : closure C ⊆ C := hC.2 ⟨Z.support.2.closure_subset_iff.mpr hC.1.1, hC.1.2.closure⟩
      subset_closure
    exact closure_subset_iff_isClosed.mp this
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1.2 hcl
  have hηC : η ∈ C := hη.mem
  have hCeq : closure {η} = C := hη.def
  refine ⟨η, hCeq, hC.1.1 hηC, ?_, fun η' hη'Z hη'η => ?_⟩
  · rw [← hCeq] at hx; exact specializes_iff_mem_closure.2 hx
  · have hsub : closure {η'} ⊆ (Z.support : Set X) :=
      Z.support.2.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη'Z)
    have hle : C ≤ closure {η'} := by
      rw [← hCeq]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.1 hη'η))
        isClosed_closure
    have := hC.2 ⟨hsub, isIrreducible_singleton.closure⟩ hle
    have hη'C : η' ∈ C := this (subset_closure rfl)
    have h2 : η ⤳ η' := specializes_iff_mem_closure.2 (hCeq ▸ hη'C)
    exact (Specializes.antisymm hη'η h2).eq

/-- **Local step.**  At a regular point `x`, if the germ of `s` is not in `𝔪ₓ² Lₓ`, then `Z(s)`
has only one irreducible component through `x`. -/
theorem eq_of_isComp_of_not_tangent {x : X} (hreg : IsRegularLocalRing (X.presheaf.stalk x))
    (s : Γ(L, ⊤)) (hnot : (L.presheaf.Γgerm x).hom s ∉ maxSqSmul L x) {C₁ C₂ : Set X}
    (h₁ : Maximal (fun S : Set X => S ⊆ KLOS.Bertini.zeroLocus L s ∧ IsIrreducible S) C₁)
    (h₂ : Maximal (fun S : Set X => S ⊆ KLOS.Bertini.zeroLocus L s ∧ IsIrreducible S) C₂)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  obtain ⟨F⟩ := KLOS.Bertini.S16.exists_frame L x
  set Z := Stacks.Chow.zeroSchemeOfSection X L s with hZ
  have hZs : KLOS.Bertini.zeroLocus L s = (Z.support : Set X) := rfl
  rw [hZs] at h₁ h₂
  have hxZ : x ∈ (Z.support : Set X) := h₁.1.1 hx₁
  have hcm : F.coord s ∈ maximalIdeal (X.presheaf.stalk x) := by
    have := (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support Z x).2 hxZ
    rw [F.stalk_zeroScheme s] at this
    exact this (Ideal.mem_span_singleton_self _)
  have hs2 : F.coord s ∉ maximalIdeal (X.presheaf.stalk x) ^ 2 := fun h =>
    hnot (germ_mem_maxSq_of_coord F s h)
  haveI := hreg
  have hQ := (quotient_isRegularLocalRing (X.presheaf.stalk x) _ hcm hs2).1
  haveI : IsDomain (X.presheaf.stalk x ⧸ Ideal.span {F.coord s}) := by
    haveI := hQ
    exact isDomain_of_isRegularLocalRing_aux _ _ (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  have hprime : (Ideal.span {F.coord s}).IsPrime :=
    Ideal.Quotient.isDomain_iff_prime _ |>.1 inferInstance
  obtain ⟨η₁, hc₁, hη₁⟩ := exists_componentGenericPoint h₁ hx₁
  obtain ⟨η₂, hc₂, hη₂⟩ := exists_componentGenericPoint h₂ hx₂
  have hbij := Stacks.Chow.bijOn_fromSpecStalk_minimalPrimes Z x
  obtain ⟨q₁, hq₁, rfl⟩ := hbij.surjOn hη₁
  obtain ⟨q₂, hq₂, rfl⟩ := hbij.surjOn hη₂
  have key : ∀ q : PrimeSpectrum (X.presheaf.stalk x),
      q.asIdeal ∈ (IdealSheafData.stalk Z x).minimalPrimes → q.asIdeal = Ideal.span {F.coord s} := by
    intro q hq
    rw [F.stalk_zeroScheme s] at hq
    exact le_antisymm (hq.2 ⟨hprime, le_rfl⟩ hq.1.2) hq.1.2
  have : q₁ = q₂ := PrimeSpectrum.ext ((key q₁ hq₁).trans (key q₂ hq₂).symm)
  rw [← hc₁, ← hc₂, this]

end KLOS.Ji.SReg

end
