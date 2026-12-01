module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeCurveDegreeLocallyConstant
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeCurveDegreeBaseChange
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.DegreeIso
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeZero.ResidueDegree
public import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

set_option maxSynthPendingDepth 3

/-!
# Constancy of the fibre degree (helpers for `degZero_pullback_mem`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.DegConst

theorem pullbackPicardHom_eq_schemePullbackClass {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (x : Y.picardGroup) : pullbackPicardHom φ x = Stacks.Picard.schemePullbackClass φ x := by
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
  exact (pullbackPicardHom_picardClass φ L hL).trans
    (Stacks.Picard.pullbackClass_classOf _ _ _).symm

theorem isIso_fromSpecResidueField_of_field {L : Type u} [Field L] (t : Spec (CommRingCat.of L)) :
    IsIso ((Spec (CommRingCat.of L)).fromSpecResidueField t) := by
  obtain rfl : t = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  exact isIso_fromSpecResidueField_closedPoint L

theorem topologicalKrullDim_fiber_le {X : Scheme.{u}} {L : Type u} [Field L]
    (s : X ⟶ Spec (CommRingCat.of L)) (hd : topologicalKrullDim X ≤ 1)
    (t : Spec (CommRingCat.of L)) : topologicalKrullDim (s.fiber t) ≤ 1 := by
  haveI := isIso_fromSpecResidueField_of_field t
  haveI : IsIso (s.fiberι t) := (IsPullback.of_hasPullback s _).isIso_fst_of_isIso
  exact (IsHomeomorph.topologicalKrullDim_eq _ (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
    (asIso (s.fiberι t)))).isHomeomorph).trans_le hd

theorem ofSchemeDegree_eq_invertibleCurveDegreeHom (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (hd : topologicalKrullDim X ≤ 1) :
    Stacks.Picard.ofSchemeDegree k f hd = invertibleCurveDegreeHom k f hd := by
  ext x
  rfl

/-- The degree at the point `t` of a proper curve over a field is the degree. -/
theorem relativeInvertibleDegreeHomAt_eq {X : Scheme.{u}} {L : Type u} [Field L]
    (s : X ⟶ Spec (CommRingCat.of L)) [IsProper s] (hd : topologicalKrullDim X ≤ 1)
    (hdim' : ∀ t, topologicalKrullDim (s.fiber t) ≤ 1) (t : Spec (CommRingCat.of L))
    (y : Stacks.Picard.ofScheme X) :
    relativeInvertibleDegreeHomAt s hdim' t y = Stacks.Picard.ofSchemeDegree L s hd y := by
  haveI hψ := isIso_fromSpecResidueField_of_field t
  haveI : IsIso (s.fiberι t) := (IsPullback.of_hasPullback s _).isIso_fst_of_isIso
  set ψ := (Spec (CommRingCat.of L)).fromSpecResidueField t with hψdef
  haveI : IsIso (Spec.preimage ψ) :=
    ⟨Spec.preimage (inv ψ), Spec.map_injective (by simp [Spec.map_comp]),
      Spec.map_injective (by simp [Spec.map_comp])⟩
  have hsq : s.fiberToSpecResidueField t ≫ Spec.map (Spec.preimage ψ) = s.fiberι t ≫ s := by
    rw [Spec.map_preimage]
    exact pullback.condition.symm
  haveI : IsProper (s.fiberToSpecResidueField t ≫ Spec.map (Spec.preimage ψ)) := by
    rw [hsq]; infer_instance
  rw [relativeInvertibleDegreeHomAt_apply, ← ofSchemeDegree_eq_invertibleCurveDegreeHom]
  calc _ = Stacks.Picard.ofSchemeDegree L
        (s.fiberToSpecResidueField t ≫ Spec.map (Spec.preimage ψ)) (hdim' t)
        (Stacks.Picard.schemePullbackClass (s.fiberι t) y) :=
      (Stacks.Picard.ofSchemeDegree_comp_SpecMap_of_isIso L
        ((Spec (CommRingCat.of L)).residueField t) _ (Spec.preimage ψ) (hdim' t) _).symm
    _ = Stacks.Picard.ofSchemeDegree L (s.fiberι t ≫ s) (hdim' t)
        (Stacks.Picard.schemePullbackClass (s.fiberι t) y) :=
      Stacks.Picard.ofSchemeDegree_congr_structureMap L hsq (hdim' t) _
    _ = _ := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso L s (s.fiberι t)
        hd (hdim' t) y

/-- The degree of the pullback of `x` to the base change of `π` along a point `g : Spec L ⟶ U` is
the relative degree function of `x` evaluated at the image of `g`. -/
theorem ofSchemeDegree_pullback_eq {T U : Scheme.{u}} (π : T ⟶ U) [IsProper π]
    (hdim : ∀ u : U, topologicalKrullDim (π.fiber u) ≤ 1) {L : Type u} [Field L]
    (g : Spec (CommRingCat.of L) ⟶ U) [IsProper (pullback.snd π g)]
    (hd : topologicalKrullDim (pullback π g : Scheme.{u}) ≤ 1) (x : Stacks.Picard.ofScheme T)
    (t : Spec (CommRingCat.of L)) :
    Stacks.Picard.ofSchemeDegree L (pullback.snd π g) hd
        (Stacks.Picard.schemePullbackClass (pullback.fst π g) x) =
      relativeInvertibleDegreeHom π hdim x (g t) := by
  rw [← relativeInvertibleDegreeHomAt_eq (pullback.snd π g) hd
    (topologicalKrullDim_fiber_le _ hd) t]
  exact relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (IsPullback.of_hasPullback π g) hdim (topologicalKrullDim_fiber_le _ hd) t x

theorem topologicalKrullDim_le_one_of_smooth {Y : Scheme.{u}} {K : Type u} [Field K]
    (q : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 q] :
    topologicalKrullDim Y ≤ 1 := by
  rcases isEmpty_or_nonempty Y with h | h
  · haveI : IsEmpty (TopologicalSpace.IrreducibleCloseds Y) :=
      ⟨fun s => by obtain ⟨y, _⟩ := s.2.nonempty; exact h.false y⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  · rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 q]
    simp

theorem smoothOfRelativeDimension_snd {T U V : Scheme.{u}} (π : T ⟶ U)
    [SmoothOfRelativeDimension 1 π] (g : V ⟶ U) : SmoothOfRelativeDimension 1 (pullback.snd π g) := by
  let := smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback π g) inferInstance

theorem topologicalKrullDim_fiber_le_one_of_smooth {T U : Scheme.{u}} (π : T ⟶ U)
    [SmoothOfRelativeDimension 1 π] (u : U) : topologicalKrullDim (π.fiber u) ≤ 1 := by
  have := smoothOfRelativeDimension_snd π (U.fromSpecResidueField u)
  exact @topologicalKrullDim_le_one_of_smooth _ _ _ (π.fiberToSpecResidueField u) this

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- **Constancy of the fibre degree.**  For a smooth projective family `π : T ⟶ U` of curves and a
chart `Spec k[X]_f ↪ U`, a class that has degree `0` on the fibre over one rational point of the
chart has degree `0` on every fibre `T_ψ` over a field-valued point `ψ` of the chart. -/
theorem degZero_pullback_mem_aux (c : Chart p Ab) (π : T ⟶ U)
    [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π] (hfp : FinitePresentation π)
    (ha : Nonempty (Ab →ₐ[k] k)) (x : degZero c π)
    {L : Type u} [Field L] (ψ : Ab →+* L) :
    pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π ψ) := by
  obtain ⟨φ⟩ := ha
  have hdim := topologicalKrullDim_fiber_le_one_of_smooth π
  let x' : Stacks.Picard.ofScheme T := x.1
  have hlc := isLocallyConstant_relativeInvertibleDegreeHom π hfp hdim x'
  have hlc' : IsLocallyConstant (fun w : Spec (CommRingCat.of (Ab)) =>
      relativeInvertibleDegreeHom π hdim x' (c.ι w)) := hlc.comp_continuous c.ι.continuous
  -- the rational fibre at `a`
  have hxa : x.1 ∈ fibreDegZero π (c.pt φ).1 := by
    have := x.2
    simp only [degZero, AddSubgroup.mem_iInf] at this
    exact this φ
  have hsm := smoothOfRelativeDimension_snd π (c.pt φ).1
  have h0 : relativeInvertibleDegreeHom π hdim x' ((c.pt φ).1 (IsLocalRing.closedPoint k)) = 0 := by
    have hp : IsProper (fibreStructure π (c.pt φ).1) := inferInstanceAs (IsProper (pullback.snd _ _))
    have hd : topologicalKrullDim (fibre π (c.pt φ).1) ≤ 1 :=
      @topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π (c.pt φ).1) hsm
    have := hxa
    simp only [fibreDegZero, AddSubgroup.mem_comap, AddSubgroup.mem_iInf] at this
    have h1 := this hp hd
    rw [AddMonoidHom.mem_ker, pullbackPicardHom_eq_schemePullbackClass] at h1
    rw [← h1]
    exact (ofSchemeDegree_pullback_eq π hdim (c.pt φ).1 hd x' (IsLocalRing.closedPoint k)).symm
  -- conclude
  rw [picDegZero, AddSubgroup.mem_iInf]
  intro hp
  rw [AddSubgroup.mem_iInf]
  intro hd
  rw [AddMonoidHom.mem_ker, pullbackPicardHom_eq_schemePullbackClass]
  have e := ofSchemeDegree_pullback_eq π hdim (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) hd x'
    (IsLocalRing.closedPoint L)
  refine e.trans ?_
  rw [← h0]
  exact hlc'.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)

end KLOS.Neron.Spec.G.DegConst

end
