module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

set_option maxSynthPendingDepth 3

/-!
# A divisor with an invertible `SheafModel` is locally principal (converse of `OD_isInvertible`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField]

/-- A codimension-one point has a rational function of order exactly `1` there. -/
theorem exists_ord_eq_one [IsNormal X] (Z : CodimOne X) :
    ∃ π : X.functionField, π ≠ 0 ∧ X.ord π Z.1 = 1 := by
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk Z.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk Z.1)
  exact ⟨_, (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero,
    Stacks.BombieriStepanov.ord_algebraMap_irreducible Z.2 hϖ⟩

/-- Two distinct points of codimension one are not related by specialization. -/
theorem not_specializes_codimOne {y z : X} (hy : Order.coheight y = 1) (hz : Order.coheight z = 1)
    (hne : y ≠ z) : ¬ y ⤳ z := by
  intro h
  have hlt : z < y := lt_of_le_not_ge h (fun h' => hne (Specializes.antisymm h h').eq)
  have := Order.coheight_strictAnti hlt (by simp [hy])
  rw [hy, hz] at this
  exact lt_irrefl _ this

/-- Near a codimension-one point `Z`, a nonzero rational function has order `0` at every other
codimension-one point. -/
theorem exists_open_ord_eq_zero (Z : CodimOne X) {g : X.functionField} (hg : g ≠ 0) :
    ∃ W : X.Opens, Z.1 ∈ W ∧ ∀ y : CodimOne X, y.1 ∈ W → y ≠ Z → X.ord g y.1 = 0 := by
  classical
  obtain ⟨V, hV, hfin⟩ := Stacks.Chow.locallyFiniteSupport_ord X g Z.1
  set T : Set X := {y | y ∈ V ∧ y ≠ Z.1 ∧ X.ord g y ≠ 0} with hT
  have hTfin : T.Finite := hfin.subset fun y hy => ⟨hy.1, hy.2.2⟩
  have hcl : IsClosed (⋃ y ∈ T, closure ({y} : Set X)) :=
    hTfin.isClosed_biUnion fun y _ => isClosed_closure
  refine ⟨⟨interior V ∩ (⋃ y ∈ T, closure ({y} : Set X))ᶜ, isOpen_interior.inter hcl.isOpen_compl⟩,
    ⟨mem_interior_iff_mem_nhds.2 hV, ?_⟩, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro y hy hZ
    have hy1 : Order.coheight y = 1 := by
      by_contra h
      exact hy.2.2 (Scheme.ord_eq_zero_of_coheight_neq_one h g)
    have := not_specializes_codimOne hy1 Z.2 hy.2.1
    exact this (specializes_iff_mem_closure.2 hZ)
  · intro y hyW hyZ
    by_contra hne
    have hyT : y.1 ∈ T := ⟨interior_subset hyW.1, fun e => hyZ (Subtype.ext e), hne⟩
    exact hyW.2 (Set.mem_biUnion hyT (subset_closure rfl))

theorem SheafModel.isLocPrincipal [IsNormal X] {S : KStr X κ} {E : Div X}
    (Mo : SheafModel S E) : E.IsLocPrincipal := by
  classical
  haveI : Stacks.Ample.IsInvertibleModule X Mo.M := Mo.inv
  haveI : Stacks.Ample.IsInvertibleModule X (OD E) :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ Mo.isoOD
  intro x
  obtain ⟨V, hxV, ⟨tr⟩⟩ := Stacks.SectionProduct.exists_trivialization_at (OD E) x
  have hVne : Nonempty V := ⟨⟨x, hxV⟩⟩
  let s : odGroup E V := Stacks.NonvanishingOpen.basis tr
  have hs0 : s.1 ≠ 0 := by
    intro h0
    have hs : Stacks.NonvanishingOpen.basis tr = (0 : Γ(OD E, V)) := Subtype.ext h0
    have h1 := Stacks.NonvanishingOpen.triv_basis tr
    rw [hs, show Stacks.NonvanishingOpen.triv tr (𝟙 V) (0 : Γ(OD E, V)) = 0 from
      (tr.θ V (𝟙 V)).map_zero] at h1
    have h2 := congrArg (X.germToFunctionField V) h1
    simp at h2
  have hsc : ∀ Z : CodimOne X, Z.1 ∈ V → 0 ≤ X.ord s.1 Z.1 + E Z := fun Z hZ =>
    (s.2.resolve_left hs0).2 Z hZ
  have key : ∀ Z : CodimOne X, Z.1 ∈ V → X.ord s.1 Z.1 + E Z = 0 := by
    intro Z hZ
    by_contra hne
    have hc : 1 ≤ X.ord s.1 Z.1 + E Z := by have := hsc Z hZ; omega
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one Z
    obtain ⟨W, hZW, hW⟩ := exists_open_ord_eq_zero Z hπ0
    let W' : X.Opens := W ⊓ V
    have hZW' : Z.1 ∈ W' := ⟨hZW, hZ⟩
    haveI : Nonempty W' := ⟨⟨Z.1, hZW'⟩⟩
    have hle : W' ≤ V := inf_le_right
    have hcond : ∀ Y : CodimOne X, Y.1 ∈ W' → 0 ≤ X.ord (s.1 * π⁻¹) Y.1 + E Y := by
      intro Y hY
      rw [Scheme.ord_mul hs0 (inv_ne_zero hπ0), ord_inv hπ0]
      by_cases hYZ : Y = Z
      · subst hYZ
        have := hsc Y (hle hY)
        omega
      · have := hW Y hY.1 hYZ
        have := hsc Y (hle hY)
        omega
    let t' : odGroup E W' := ⟨s.1 * π⁻¹, Or.inr ⟨⟨Z.1, hZW'⟩, hcond⟩⟩
    have hu := Stacks.SectionProduct.eq_triv_smul_res_basis tr (homOfLE hle) (t' : Γ(OD E, W'))
    set a := Stacks.NonvanishingOpen.triv tr (homOfLE hle) (t' : Γ(OD E, W')) with ha
    have hval := congrArg Subtype.val hu
    change s.1 * π⁻¹ = (a • odRes E hle s).1 at hval
    rw [odSMul_val, odGerm_of_nonempty, odRes_val_of_nonempty E hle ⟨Z.1, hZW'⟩] at hval
    have hgerm : X.germToFunctionField W' a = π⁻¹ :=
      mul_right_cancel₀ hs0 (by rw [← hval]; ring)
    haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk Z.2
    have h2 := Scheme.algebraMap_germ_eq_germToFunctionField X hZW' a
    have hge : X.presheaf.germ W' Z.1 hZW' a ≠ 0 := fun h0 =>
      inv_ne_zero hπ0 (by rw [← hgerm, ← h2, h0, map_zero])
    have hnn := Stacks.BombieriStepanov.ord_algebraMap_nonneg Z.2 hge
    rw [h2, hgerm, ord_inv hπ0, hπ] at hnn
    omega
  exact ⟨V, hxV, s.1, hs0, fun Z hZ => by have := key Z hZ; omega⟩

end KLOS

end
