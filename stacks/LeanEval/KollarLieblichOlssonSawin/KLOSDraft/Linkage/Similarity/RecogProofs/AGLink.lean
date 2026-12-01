module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.Hartogs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs

set_option maxSynthPendingDepth 3

/-!
# From a divisor class to a section with prescribed divisor (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

open Stacks.Divisors in
/-- The order of vanishing of a regular meromorphic section along a prime divisor is `ordAt`
of its generic value. -/
theorem orderOfVanishingMeromorphic_eq_ordAt
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (σ : MeromorphicSection X.sheaf L) (hσ : IsRegularMeromorphicSection X.sheaf L σ)
    (Z : AlgebraicGeometry.PrimeDivisor X) :
    orderOfVanishingMeromorphic X L σ hσ Z =
      ordAt L (haveI := AlgebraicGeometry.isQuasicoherent_of_isInvertible L;
        meromorphicGenericValue X L σ) Z.genericPoint := by
  haveI := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  obtain ⟨⟨m, hm, a, ha⟩, hq⟩ := (orderOfVanishingMeromorphicData X L σ hσ Z).2
  have hv : meromorphicGenericValue X L σ =
      a • toGenericStalk L Z.genericPoint m :=
    meromorphicGenericValue_eq X L σ _ ha
  have hmb : IsStalkBasis L Z.genericPoint m :=
    (isStalkBasis_iff_span_eq_top L _ m).2 hm
  rw [ordAt_eq ⟨m, hmb, hv⟩]
  exact hq m hm a ha

/-- If the invertible sheaf `L` has the class of an effective divisor `D`, then `L` has a global
section whose divisor is exactly `D`. -/
theorem exists_section_of_hasDivClass (D : Div X) (hD : 0 ≤ D) (h : HasDivClass L D) :
    ∃ t : Γ(L, ⊤), genVal L t ≠ 0 ∧ ∀ y : CodimOne X, ordAt L (genVal L t) y.1 = D y := by
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  haveI := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  obtain ⟨W, hWD, hcl⟩ := h
  obtain ⟨σ, hσ⟩ := exists_isRegularMeromorphicSection_of_isIntegral X L
  have hcl' : ((weilDivisorOfMeromorphicSection X L σ hσ : AlgebraicGeometry.WeilDivisor X) :
      weilDivisorClassGroup X) = (W : weilDivisorClassGroup X) :=
    (weilDivisorClassOfInvertibleSheaf_eq X L σ hσ).symm.trans hcl
  obtain ⟨f, hf⟩ := (mem_principalWeilDivisors_iff X _).1 (QuotientAddGroup.eq.1 hcl')
  set v₀ := meromorphicGenericValue X L σ with hv₀
  have hv₀ne : v₀ ≠ 0 := meromorphicGenericValue_ne_zero X L σ hσ
  set c : X.functionField := (Stacks.Chow.rationalFunctionsEquivFunctionField X).val
    (f : Stacks.Chow.rationalFunctions X) with hcdef
  have hc : c ≠ 0 :=
    (f.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField X).val.toRingHom).ne_zero
  have hvne : c • v₀ ≠ 0 := fun h0 => hv₀ne ((smul_eq_zero.mp h0).resolve_left hc)
  have key : ∀ y : CodimOne X, ordAt L (c • v₀) y.1 = D y := fun y => by
    rw [ordAt_smul hc hv₀ne, ← hWD y]
    have h1 := congrArg (fun E : AlgebraicGeometry.WeilDivisor X => E.val (codimOneEquivPrimeDivisor X y)) hf
    simp only [principalDivisor_apply, genericPoint_codimOneEquivPrimeDivisor,
      weilDivisorOfMeromorphicSection_apply, AddSubgroup.coe_add, AddSubgroup.coe_neg] at h1
    have hσy : orderOfVanishingMeromorphic X L σ hσ (codimOneEquivPrimeDivisor X y) =
        ordAt L v₀ y.1 := by
      rw [orderOfVanishingMeromorphic_eq_ordAt σ hσ, genericPoint_codimOneEquivPrimeDivisor]
    have h2 : X.ord c y.1 = -orderOfVanishingMeromorphic X L σ hσ
        (codimOneEquivPrimeDivisor X y) + W.val (codimOneEquivPrimeDivisor X y) := h1
    omega
  obtain ⟨t, ht⟩ := exists_global_of_ordAt_nonneg (L := L) (c • v₀)
    (fun y => (key y) ▸ hD y)
  exact ⟨t, ht ▸ hvne, fun y => ht ▸ key y⟩

end KLOS.Lsim

end
