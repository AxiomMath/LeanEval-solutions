module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

set_option maxSynthPendingDepth 3

/-!
# Small curve leaves of `TDeg/Leaves.lean`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

theorem fieldDeg_eq_degreeOver_proof {C Γ : Scheme.{u}} [IsIntegral C] [IsIntegral Γ] (g : C ⟶ Γ)
    [LocallyOfFiniteType g] [IsDominant g] (h : g.base (genericPoint C) = genericPoint Γ) :
    KLOS.fieldDeg g h = degreeOver g := by
  unfold KLOS.fieldDeg degreeOver
  have key : ∀ (z : Γ) (hz : g (genericPoint C) = z),
      (hz ▸ g.stalkMap (genericPoint C)).hom =
        (g.stalkMap (genericPoint C)).hom.comp
          (Γ.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom.hom := by
    intro z hz
    subst hz
    ext x
    simp
  have : KLOS.fieldHom g h = dominantFunctionFieldMap g := by
    unfold KLOS.fieldHom dominantFunctionFieldMap
    exact (key _ h).symm
  rw [this]

theorem residueDegree_pos_proof {Γ : Scheme.{u}} (gΓ : Γ ⟶ Spec (.of k)) [LocallyOfFiniteType gΓ]
    (t : Γ) (ht : IsClosed ({t} : Set Γ)) : 0 < Stacks.EtaleCohomology.residueDegree gΓ t :=
  Stacks.EtaleCohomology.residueDegree_pos gΓ t ht

/-- Corrected statement of `curve_infinite`: the structure morphism `f` (locally of finite type
over a field) must be part of the statement; for `X = Spec` of a DVR, the generic point has height
one and finite closure. -/
theorem curve_infinite_proof (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (c : X)
    (hc : KLOS.IsCurvePt c) : (closure {c} : Set X).Infinite := by
  intro hfin
  have hnotmin : ¬ IsMin c := by
    intro hmin
    have h0 : height c = 0 := Order.height_eq_zero.mpr hmin
    have h1 : height c = 1 := hc
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨y, hyc⟩ : ∃ y, y < c := by
    simp only [IsMin, not_forall] at hnotmin
    obtain ⟨x, hx, hx'⟩ := hnotmin
    exact ⟨x, lt_of_le_not_ge hx hx'⟩
  have hyc' : y ∈ closure {c} ∧ y ≠ c := by
    refine ⟨?_, hyc.ne⟩
    rw [← specializes_iff_mem_closure]
    exact Scheme.le_iff_specializes.mp hyc.le
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  set Z' : Set X := closure {c} \ {c} with hZ'
  have hZ'fin : Z'.Finite := hfin.subset Set.diff_subset
  have hZ'closed : IsClosed Z' := by
    have : Z' = ⋃ y ∈ Z', closure {y} := by
      apply Set.Subset.antisymm
      · intro y hy
        exact Set.mem_biUnion hy (subset_closure rfl)
      · intro z hz
        simp only [Set.mem_iUnion] at hz
        obtain ⟨y, hy, hzy⟩ := hz
        have hyc : y ∈ closure {c} := hy.1
        have hzc : z ∈ closure {c} := closure_minimal (by simpa using hyc) isClosed_closure hzy
        refine ⟨hzc, ?_⟩
        intro hzeq
        have h1 : c ∈ closure {y} := hzeq ▸ hzy
        have h2 : y ∈ closure {c} := hyc
        exact hy.2 (Inseparable.eq <| Specializes.antisymm (specializes_iff_mem_closure.mpr h1)
          (specializes_iff_mem_closure.mpr h2))
    rw [this]
    exact hZ'fin.isClosed_biUnion fun _ _ => isClosed_closure
  have hloc : IsLocallyClosed ({c} : Set X) := by
    have : ({c} : Set X) = closure {c} ∩ Z'ᶜ := by
      ext z; simp only [hZ', Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_diff, not_and, not_not]
      exact ⟨fun h => ⟨h ▸ subset_closure rfl, fun _ => h⟩, fun h => h.2 h.1⟩
    rw [this]
    exact isClosed_closure.isLocallyClosed.inter hZ'closed.isOpen_compl.isLocallyClosed
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty c) hloc
  have : z = c := hz
  subst this
  have : IsClosed ({z} : Set X) := hzc
  rw [this.closure_eq] at hyc'
  exact hyc'.2 (by simpa using hyc'.1)

section Dim1

open TopologicalSpace

/-- In a topological space, a chain of three irreducible closed sets gives dimension `≥ 2`. -/
theorem two_le_topologicalKrullDim_of_chain {Y : Type*} [TopologicalSpace Y]
    (a b c : IrreducibleCloseds Y) (h1 : a < b) (h2 : b < c) : 2 ≤ topologicalKrullDim Y := by
  let p : LTSeries (IrreducibleCloseds Y) := RelSeries.mk 2 ![a, b, c] (by
    intro i; fin_cases i <;> simpa)
  exact_mod_cast LTSeries.length_le_krullDim p

/-- In an integral scheme of dimension one, every point other than the generic point is closed. -/
theorem isClosed_singleton_of_ne_genericPoint {Y : Scheme.{u}} [IsIntegral Y]
    (hY : topologicalKrullDim Y = 1) {y : Y} (hy : y ≠ genericPoint Y) :
    IsClosed ({y} : Set Y) := by
  by_contra hcl
  have : ¬ closure ({y} : Set Y) ⊆ {y} := fun h =>
    hcl (closure_subset_iff_isClosed.mp h)
  obtain ⟨w, hw, hwy⟩ := Set.not_subset.mp this
  let mk : Y → IrreducibleCloseds Y := fun z =>
    ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hwy' : mk w < mk y := by
    refine lt_of_le_not_ge ?_ ?_
    · show closure {w} ⊆ closure {y}
      exact closure_minimal (by simpa using hw) isClosed_closure
    · intro h
      have h' : closure ({y} : Set Y) ⊆ closure {w} := h
      have : y ∈ closure ({w} : Set Y) := h' (subset_closure rfl)
      have hw' : w ∈ closure ({y} : Set Y) := hw
      exact hwy (Inseparable.eq (Specializes.antisymm (specializes_iff_mem_closure.mpr this)
        (specializes_iff_mem_closure.mpr hw')) ▸ rfl)
  have hyη : mk y < mk (genericPoint Y) := by
    refine lt_of_le_not_ge ?_ ?_
    · show closure {y} ⊆ closure {genericPoint Y}
      rw [(genericPoint_spec Y).def]
      exact Set.subset_univ _
    · intro h
      have h' : closure ({genericPoint Y} : Set Y) ⊆ closure {y} := h
      have : genericPoint Y ∈ closure ({y} : Set Y) := h' (subset_closure rfl)
      have hy' : y ∈ closure ({genericPoint Y} : Set Y) := by
        rw [(genericPoint_spec Y).def]; trivial
      exact hy (Inseparable.eq (Specializes.antisymm (specializes_iff_mem_closure.mpr this)
        (specializes_iff_mem_closure.mpr hy')))
  have := two_le_topologicalKrullDim_of_chain _ _ _ hwy' hyη
  rw [hY] at this
  exact absurd this (by decide)

/-- A proper closed subset of a noetherian integral scheme of dimension one is finite. -/
theorem finite_of_closed_ne_univ {Y : Scheme.{u}} [IsIntegral Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y = 1) {Z : Set Y} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    Z.Finite := by
  obtain ⟨S, hSfin, hScl, hSirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hSfin.sUnion fun t ht => ?_
  have hsub : t ⊆ ⋃₀ S := Set.subset_sUnion_of_mem ht
  have hirr := hSirr t ht
  have hgen := hirr.isGenericPoint_genericPoint_closure
  rw [(hScl t ht).closure_eq] at hgen
  set z := hirr.genericPoint
  have hzt : z ∈ t := hgen.mem
  have hzne : z ≠ genericPoint Y := by
    intro h
    apply hne
    rw [Set.eq_univ_iff_forall]
    intro y
    apply hsub
    rw [← hgen.def]
    have : y ∈ closure ({genericPoint Y} : Set Y) := by
      rw [(genericPoint_spec Y).def]; trivial
    rwa [h]
  have hzcl := isClosed_singleton_of_ne_genericPoint hY hzne
  rw [← hgen.def, hzcl.closure_eq]
  exact Set.finite_singleton _

end Dim1

/-- In an integral scheme of dimension one the generic point is not closed. -/
theorem not_isClosed_genericPoint {Y : Scheme.{u}} [IsIntegral Y]
    (hY : topologicalKrullDim Y = 1) : ¬ IsClosed ({genericPoint Y} : Set Y) := by
  intro h
  have h1 : (Set.univ : Set Y) = {genericPoint Y} := by
    rw [← (genericPoint_spec Y).def, h.closure_eq]
  haveI : Subsingleton Y := ⟨fun a b => by
    have ha : a ∈ ({genericPoint Y} : Set Y) := h1 ▸ Set.mem_univ a
    have hb : b ∈ ({genericPoint Y} : Set Y) := h1 ▸ Set.mem_univ b
    exact ha.trans hb.symm⟩
  haveI : Subsingleton (TopologicalSpace.IrreducibleCloseds Y) := ⟨fun a b => by
    apply TopologicalSpace.IrreducibleCloseds.ext
    obtain ⟨x, hx⟩ := a.2.nonempty
    obtain ⟨y, hy⟩ := b.2.nonempty
    have hxy : x = y := Subsingleton.elim _ _
    subst hxy
    ext z
    have : z = x := Subsingleton.elim _ _
    subst this
    exact ⟨fun _ => hy, fun _ => hx⟩⟩
  have := Order.krullDim_nonpos_of_subsingleton (α := TopologicalSpace.IrreducibleCloseds Y)
  change topologicalKrullDim Y ≤ 0 at this
  rw [hY] at this
  exact absurd this (by decide)

theorem fibre_finite_of_dominant_proof {C Γ : Scheme.{u}} [IsIntegral C] [IsIntegral Γ]
    (pC : C ⟶ Spec (.of k)) (pΓ : Γ ⟶ Spec (.of k)) [IsProper pC] [IsProper pΓ] (g : C ⟶ Γ)
    (hg : g ≫ pΓ = pC) [IsDominant g] (hC : topologicalKrullDim C = 1)
    (hΓ : topologicalKrullDim Γ = 1) :
    LocallyQuasiFinite g ∧ ∀ t : Γ, IsClosed ({t} : Set Γ) → (g.base ⁻¹' {t}).Finite := by
  have hLFT : LocallyOfFiniteType g := by
    subst hg; exact locallyOfFiniteType_of_comp g pΓ
  have hQC : QuasiCompact g := by
    subst hg
    have : QuasiCompact (g ≫ pΓ) := inferInstance
    exact QuasiCompact.of_comp g pΓ
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian pC
  haveI : CompactSpace C := compactSpace_of_universallyClosed pC
  haveI : IsNoetherian C := ⟨⟩
  have hgen : g (genericPoint C) = genericPoint Γ :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  have hfin : ∀ s : Γ, (g ⁻¹' {s}).Finite := by
    intro s
    by_cases hs : s = genericPoint Γ
    · subst hs
      refine (Set.finite_singleton (genericPoint C)).subset ?_
      intro c hc
      by_contra hcne
      have hcl : IsClosed ({c} : Set C) :=
        isClosed_singleton_of_ne_genericPoint hC hcne
      haveI : JacobsonSpace Γ := LocallyOfFiniteType.jacobsonSpace pΓ
      have h1 := Scheme.Hom.closePoints_subset_preimage_closedPoints g
        (mem_closedPoints_iff.mpr hcl)
      have h2 : IsClosed ({g c} : Set Γ) := mem_closedPoints_iff.mp h1
      have hc' : g c = genericPoint Γ := hc
      rw [hc'] at h2
      exact not_isClosed_genericPoint hΓ h2
    · refine finite_of_closed_ne_univ hC ?_ ?_
      · exact (isClosed_singleton_of_ne_genericPoint hΓ hs).preimage g.continuous
      · intro h
        have : genericPoint C ∈ g ⁻¹' {s} := h ▸ Set.mem_univ _
        exact hs (this.symm.trans hgen)
  exact ⟨locallyQuasiFinite_iff_finite_preimage_singleton.mpr hfin, fun t _ => hfin t⟩

end KLOS.P648.TDeg.Leaf

end
