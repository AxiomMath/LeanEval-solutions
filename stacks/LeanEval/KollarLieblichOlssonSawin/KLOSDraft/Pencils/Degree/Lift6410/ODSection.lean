module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Bridge

set_option maxSynthPendingDepth 3

/-!
# The canonical section `1` of `𝒪(E)` has divisor `E` (without `hasDivClass_OD`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Opposite KLOS.Lsim Stacks.Divisors

universe u

namespace KLOS.Lift6410.ODS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The germ of the basis of a sectionwise trivialisation is a stalk basis. -/
theorem isStalkBasis_germ_basis {M : X.Modules} {V : X.Opens}
    (t : Stacks.SheafDescent.Trivialization X.presheaf M.val V) {y : X} (hy : y ∈ V) :
    IsStalkBasis M y (M.presheaf.germ V y hy (Stacks.NonvanishingOpen.basis t)) := by
  refine isStalkBasis_germ_of_bijective_smul _ (fun W hW => ⟨fun c c' h => ?_, fun u => ?_⟩) y hy
  · have h1 := congrArg (Stacks.NonvanishingOpen.triv t (homOfLE hW)) h
    simpa [Stacks.NonvanishingOpen.triv_smul, Stacks.NonvanishingOpen.triv_res_basis] using h1
  · refine ⟨Stacks.NonvanishingOpen.triv t (homOfLE hW) u, ?_⟩
    apply (t.θ W (homOfLE hW)).injective
    change Stacks.NonvanishingOpen.triv t (homOfLE hW) _ = Stacks.NonvanishingOpen.triv t (homOfLE hW) u
    rw [Stacks.NonvanishingOpen.triv_smul, Stacks.NonvanishingOpen.triv_res_basis, mul_one]

theorem coordinate_od {E : Div X} (hE : E.IsLocPrincipal) (s : Γ(OD E, ⊤)) (y : X) :
    haveI := OD_isInvertibleModule hE
    ∃ g : X.functionField, g ≠ 0 ∧ (∀ Z : CodimOne X, y ∈ closure {Z.1} → X.ord g⁻¹ Z.1 = E Z) ∧
      IsCoordinateAt (OD E) y (genVal (OD E) s) (odSecVal E s * g⁻¹) := by
  haveI := OD_isInvertibleModule hE
  obtain ⟨U, hyU, g, hg0, hg⟩ := hE y
  have hU : (U : Set X).Nonempty := ⟨y, hyU⟩
  haveI : Nonempty U := ⟨⟨y, hyU⟩⟩
  refine ⟨g, hg0, ?_, ?_⟩
  · intro Z hZ
    have hZU : Z.1 ∈ U := by
      have : Z.1 ⤳ y := specializes_iff_mem_closure.2 hZ
      exact this.mem_open U.isOpen hyU
    rw [ord_inv hg0]
    have := hg Z hZU
    omega
  · set t := odTrivialization E hU hg hg0 with ht
    have hsV : (OD E).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
        Stacks.NonvanishingOpen.trivTop t s • Stacks.NonvanishingOpen.basis t :=
      Stacks.NonvanishingOpen.eq_triv_smul_basis t _
    have hgerm : (OD E).presheaf.germ ⊤ y trivial s =
        (X.presheaf.germ U y hyU).hom (Stacks.NonvanishingOpen.trivTop t s) •
          (OD E).presheaf.germ U y hyU (Stacks.NonvanishingOpen.basis t) := by
      rw [← TopCat.Presheaf.germ_res_apply (i := homOfLE (le_top : U ≤ ⊤)) (OD E).presheaf y hyU s,
        hsV]
      exact Scheme.Modules.germ_smul (OD E) hyU _ _
    have hval : algebraMap (X.presheaf.stalk y) X.functionField
        ((X.presheaf.germ U y hyU).hom (Stacks.NonvanishingOpen.trivTop t s)) =
          odSecVal E s * g⁻¹ := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hyU, eq_mul_inv_iff_mul_eq₀ hg0]
      exact odTrivTop_mul E hU hg hg0 s
    refine ⟨_, isStalkBasis_germ_basis t hyU, ?_⟩
    rw [← hval, ← toGenericStalk_smul, ← hgerm, genVal,
      toGenericStalk_germ (W := ⊤) (Set.mem_univ _) (Set.mem_univ _)]

/-- The canonical section `1` of `𝒪(E)` has divisor `E`. -/
theorem exists_section_OD {E : Div X} (hE : E.IsLocPrincipal) (h0 : 0 ≤ E) :
    haveI := OD_isInvertibleModule hE
    ∃ t : Γ(OD E, ⊤), KLOS.Lsim.genVal (OD E) t ≠ 0 ∧
      ∀ y : CodimOne X, KLOS.Lsim.ordAt (OD E) (KLOS.Lsim.genVal (OD E) t) y.1 = E y := by
  haveI := OD_isInvertibleModule hE
  have h1 : odSecVal E (KLOS.ODB.odOne E h0) = 1 := rfl
  refine ⟨KLOS.ODB.odOne E h0, ?_, fun y => ?_⟩
  · obtain ⟨g, hg0, -, m, hm, hsa⟩ := coordinate_od hE (KLOS.ODB.odOne E h0) (genericPoint X)
    rw [h1] at hsa
    intro h
    rw [h] at hsa
    have hb := hm.toGenericStalk (isTrivializedNear_of_isInvertible (OD E) (genericPoint X))
    have := hb.injective (a₁ := 0) (a₂ := 1 * g⁻¹) (by simpa using hsa)
    exact hg0 (by simpa using this.symm)
  · obtain ⟨g, hg0, hord, hcoord⟩ := coordinate_od hE (KLOS.ODB.odOne E h0) y.1
    rw [h1] at hcoord
    rw [ordAt_eq hcoord, one_mul]
    exact hord y (subset_closure rfl)

end KLOS.Lift6410.ODS

end
