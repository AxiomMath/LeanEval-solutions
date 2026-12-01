module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDLeaves

set_option maxSynthPendingDepth 3

/-!
# `Phi(D, c) = e_D · tDeg c` from a parameter curve (book 6.4.2 / 6.2.4 / 6.2.6)

For a non-composite pencil field `F` with parameter curve `P : PencilCurve f F` and the t-pencil
`𝒟 = pTPencil f F`: every member `D` is `tMember y_D` for a chosen vertical `y_D`; `t_D = pl y_D`
is the closed point of `Γ` below `D` and `e_D = [κ(t_D) : k]`.  For a curve `c` missing the base
locus and dominating `Γ`, `Phi(D, c) = e_D · deg(c/Γ)` for all but finitely many `D`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.P648.TDeg

universe u

namespace KLOS.Lift6410.RDG

attribute [local instance] curveSch_isIntegral PencilCurve.isIntegral PencilCurve.isLocallyNoetherian
  PencilCurve.isNormal PencilCurve.isProper

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f] {F : PencilField f}

/-- The chosen vertical prime divisor of a member of the t-pencil. -/
def memberPt (D : pTPencil f F) : CodimOne X :=
  Classical.choose (show ∃ y : CodimOne X, pVertical f F y ∧ D.1 = tMember f F y from D.2)

theorem memberPt_spec (D : pTPencil f F) :
    pVertical f F (memberPt D) ∧ D.1 = tMember f F (memberPt D) :=
  Classical.choose_spec (show ∃ y : CodimOne X, pVertical f F y ∧ D.1 = tMember f F y from D.2)

/-- The closed point of the parameter curve below the member `D`. -/
def placeOf (P : PencilCurve f F) (D : pTPencil f F) : P.Γ := (P.pl (memberPt D)).1

/-- `e_D = [κ(t_D) : k]`. -/
def eOf (P : PencilCurve f F) (D : pTPencil f F) : ℕ :=
  Stacks.EtaleCohomology.residueDegree P.gΓ (placeOf P D)

theorem placeOf_isClosed (P : PencilCurve f F) (D : pTPencil f F) :
    IsClosed ({placeOf P D} : Set P.Γ) :=
  isClosed_of_coheight_eq_one P.gΓ P.dim_eq _ (P.pl (memberPt D)).2

theorem one_le_eOf (P : PencilCurve f F) (D : pTPencil f F) : 1 ≤ eOf P D :=
  Stacks.EtaleCohomology.residueDegree_pos P.gΓ _ (placeOf_isClosed P D)


section Finite

variable (hX : NPVar X k f) (hF : F.IsPencil f) (P : PencilCurve f F)

include hX hF

/-- Only finitely many members lie over a finite set of places. -/
theorem finite_members_over {S : Set P.Γ} (hS : S.Finite) :
    {D : pTPencil f F | placeOf P D ∈ S}.Finite := by
  have hY : {y : CodimOne X | pVertical f F y ∧ (P.pl y).1 ∈ S}.Finite := by
    have hsub : {y : CodimOne X | pVertical f F y ∧ (P.pl y).1 ∈ S} ⊆
        ⋃ t ∈ S, {y | ∃ h : ∃ y0, pVertical f F y0 ∧ (P.pl y0).1 = t,
          y ∈ pComponents f F (Classical.choose h)} := by
      rintro y ⟨hy, hyS⟩
      refine Set.mem_iUnion₂.2 ⟨(P.pl y).1, hyS, ⟨y, hy, rfl⟩, ?_⟩
      have hc := Classical.choose_spec (⟨y, hy, rfl⟩ : ∃ y0, pVertical f F y0 ∧ (P.pl y0).1 = (P.pl y).1)
      exact ⟨hy, (P.pl_eq_iff y _ hy hc.1).1 (Subtype.ext hc.2.symm)⟩
    refine Set.Finite.subset (hS.biUnion fun t _ => ?_) hsub
    by_cases h : ∃ y0, pVertical f F y0 ∧ (P.pl y0).1 = t
    · refine (finite_pComponents hX F hF (Classical.choose_spec h).1).subset ?_
      rintro y ⟨h', hy⟩
      have : h' = h := rfl
      subst this
      exact hy
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro y ⟨h', -⟩
      exact absurd h' h
  refine (hY.preimage (f := memberPt (f := f) (F := F)) ?_).subset ?_
  · intro D hD D' hD' h
    exact Subtype.ext (by rw [(memberPt_spec D).2, (memberPt_spec D').2]; exact congrArg _ h)
  · intro D hD
    exact ⟨(memberPt_spec D).1, hD⟩

end Finite

section Good

variable (hX : NPVar X k f) (hF : F.IsPencil f) (hFc : F.IsRelClosed f) (P : PencilCurve f F)

include hX hF hFc

/-- The places whose fibre has several components. -/
def badPlaces (P : PencilCurve f F) : Set P.Γ :=
  {t : P.Γ | ∃ y : CodimOne X, pVertical f F y ∧ (P.pl y).1 = t ∧ ¬ (pComponents f F y).Subsingleton}

theorem finite_badPlaces : (badPlaces P).Finite := by
  have := (finite_reducible hX F hF hFc).image (fun y : CodimOne X => (P.pl y).1)
  refine this.subset ?_
  rintro t ⟨y, hy, rfl, hns⟩
  exact ⟨y, ⟨hy, hns⟩, rfl⟩

/-- For a member over a good place: `D = {y}` and `tSupp D` is the closed fibre. -/
theorem tSupp_of_good (D : pTPencil f F) (hD : placeOf P D ∉ badPlaces P) :
    tSupp D.1 = pFibre f F (memberPt D) := by
  obtain ⟨hy0, hDy⟩ := memberPt_spec D
  set y0 := memberPt D
  have hsub : (pComponents f F y0).Subsingleton := by
    by_contra h
    exact hD ⟨y0, hy0, rfl, h⟩
  have hmem0 : y0 ∈ pComponents f F y0 := ⟨hy0, rfl⟩
  have hM : tMember f F y0 = {y0} := by
    ext y'
    constructor
    · intro h
      exact hsub ⟨h.1, h.2.1⟩ hmem0
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨hy0, rfl, rfl⟩
  have hFib : pFibre f F y0 = closure {y0.1} := by
    rw [pFibre_eq_iUnion hX F hF hy0]
    have : pComponents f F y0 = {y0} :=
      Set.Subset.antisymm (fun y' h => hsub h hmem0) (by simpa using hmem0)
    rw [this]; simp
  rw [hDy, hM, hFib]; simp [tSupp]

end Good

section InterComps

/-- Components of the intersection of a curve with a finite set of closed points are the points. -/
theorem interComps_eq_of_closed (D : Set (CodimOne X)) (z : X)
    (hfin : (closure ({z} : Set X) ∩ tSupp D).Finite)
    (hcl : ∀ w ∈ closure ({z} : Set X) ∩ tSupp D, IsClosed ({w} : Set X)) :
    interComps D z = closure ({z} : Set X) ∩ tSupp D := by
  set Z := closure ({z} : Set X) ∩ tSupp D with hZ
  ext w
  constructor
  · intro hw
    exact hw.1.2 (subset_closure rfl)
  · intro hw
    have hcw : closure ({w} : Set X) = {w} := (hcl w hw).closure_eq
    refine ⟨⟨by rw [hcw]; exact isIrreducible_singleton, by rw [hcw]; exact Set.singleton_subset_iff.2 hw⟩, ?_⟩
    rintro S ⟨hSirr, hSZ⟩ hle
    rw [hcw] at hle
    intro s hs
    by_contra hsw
    have hsw' : s ≠ w := fun h => hsw (by rw [hcw]; exact h)
    have hw' : w ∈ S := hle rfl
    have hSfin : S.Finite := hfin.subset hSZ
    have hcl' : IsClosed (S \ {w}) := by
      rw [← Set.biUnion_of_singleton (S \ {w})]
      exact (hSfin.diff (t := {w})).isClosed_biUnion (f := fun x => ({x} : Set X))
        (fun x hx => hcl x (hSZ hx.1))
    obtain ⟨x, hxS, hxu, hxv⟩ := hSirr.isPreirreducible ((S \ {w})ᶜ) ({w}ᶜ)
      (isOpen_compl_iff.2 hcl') (isOpen_compl_iff.2 (hcl w hw)) ⟨w, hw', by simp⟩ ⟨s, hs, hsw'⟩
    simp at hxu hxv
    exact hxv (hxu hxS)

end InterComps

section Main

variable (hX : NPVar X k f) (hF : F.IsPencil f) (hFc : F.IsRelClosed f) (P : PencilCurve f F)
  (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
  (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F))

include hX hF hFc

/-- Book 6.4.2 / 6.2.4: for a curve `c` missing the base locus and dominating the parameter curve,
`Phi(D, c) = e_D · deg(c/Γ)` for almost all members `D`. -/
theorem phi_eq_of_dominant (hdom : IsDominant (P.curveMap c hc hcB)) :
    ∃ Ex : Set (pTPencil f F), Ex.Finite ∧ ∀ D : pTPencil f F, D ∉ Ex →
      Phi k f L D.1 c = (eOf P D : ℝ) * (P.degC c hc hcB : ℝ) := by
  haveI := P.lft_curveMap c hc hcB
  haveI := P.isProper_curveMap c hc hcB
  haveI : IsProper (curveι c ≫ f) := inferInstance
  haveI : CharZero k := hX.charZero
  set g := P.curveMap c hc hcB with hg
  have hgcomp : g ≫ P.gΓ = curveι c ≫ f := P.curveMap_comp c hc hcB
  have hCdim := topologicalKrullDim_curveSch' c hc
  obtain ⟨hLQF, -⟩ := fibre_finite_of_dominant (curveι c ≫ f) P.gΓ g hgcomp hCdim P.dim_eq
  haveI := hLQF
  have hgen : g (genericPoint (curveSch c)) = genericPoint P.Γ :=
    Stacks.Divisors.base_genericPoint_of_isDominant g
  haveI : QuasiCompact g := inferInstance
  haveI : Nontrivial P.Γ := by
    obtain ⟨y1, hy1⟩ := KLOS.Pcore.exists_vertical hX F hF
    have hgenmax : coheight (genericPoint P.Γ) = 0 := by
      rw [Order.coheight_eq_zero]
      intro b hb
      exact (genericPoint_spec P.Γ).specializes (Set.mem_univ b)
    refine ⟨⟨(P.pl y1).1, genericPoint P.Γ, fun h => ?_⟩⟩
    have h1 : coheight (P.pl y1).1 = 1 := (P.pl y1).2
    rw [h, hgenmax] at h1
    exact absurd h1 (by decide)
  haveI : LocallyOfFiniteType (curveι c ≫ f) := inferInstance
  obtain ⟨S, hS, hall⟩ := fibre_weighted_card (curveι c ≫ f) P.gΓ P.dim_eq g hgcomp hgen
  refine ⟨{D | placeOf P D ∈ S ∪ badPlaces P},
    finite_members_over hX hF P (hS.union (finite_badPlaces hX hF hFc P)), fun D hD => ?_⟩
  have hDS : placeOf P D ∉ S := fun h => hD (Or.inl h)
  have hDb : placeOf P D ∉ badPlaces P := fun h => hD (Or.inr h)
  obtain ⟨hfin, hclz, hsum⟩ := hall (placeOf P D) (placeOf_isClosed P D) hDS
  obtain ⟨hy, -⟩ := memberPt_spec D
  have hfibre : closure {c} ∩ tSupp D.1 =
      (curveι c).base '' (g.base ⁻¹' {placeOf P D}) := by
    rw [tSupp_of_good hX hF hFc P D hDb, curve_inter_pFibre P c hc hcB _ hy]
    rfl
  have hclX : ∀ z ∈ g ⁻¹' {placeOf P D}, IsClosed ({(curveι c).base z} : Set X) := by
    intro z hz
    rw [← Set.image_singleton]
    exact (curveι c).isClosedEmbedding.isClosedMap _ (hclz z hz)
  have hic : interComps D.1 c = (curveι c).base '' (g.base ⁻¹' {placeOf P D}) := by
    rw [← hfibre]
    refine interComps_eq_of_closed D.1 c (by rw [hfibre]; exact hfin.image _) ?_
    intro w hw
    rw [hfibre] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact hclX z hz
  unfold Phi
  rw [hic, finsum_mem_image (curveι_injective' c).injOn]
  have hterm : ∀ z ∈ g ⁻¹' {placeOf P D}, (cycleDegree k f L ((curveι c).base z) : ℝ) =
      (Stacks.EtaleCohomology.residueDegree (curveι c ≫ f) z : ℝ) := by
    intro z hz
    rw [cycleDegree_closedPoint L _ (hclX z hz), residueDegree_comp_closedImmersion]
    simp
  rw [finsum_mem_congr rfl hterm]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum ⊢
  rw [← Nat.cast_sum, hsum]
  have hfd : fieldDeg g hgen = degreeOver g := fieldDeg_eq_degreeOver g hgen
  rw [P.degC_of_dominant c hc hcB hdom, ← hfd]
  simp [eOf]

end Main

section Surj

variable (hX : NPVar X k f) (hF : F.IsPencil f) (hFc : F.IsRelClosed f) (P : PencilCurve f F)

include hX hF

/-- Every closed point of the parameter curve lies below a member. -/
theorem exists_member_over (t : P.Γ) (ht : IsClosed ({t} : Set P.Γ)) :
    ∃ D : pTPencil f F, placeOf P D = t := by
  have hco : coheight t = 1 := coheight_eq_one_of_isClosed P.gΓ P.dim_eq t ht
  obtain ⟨y, hy, hpl⟩ := P.pl_surj ⟨t, hco⟩
  let D : pTPencil f F := ⟨tMember f F y, y, hy, rfl⟩
  refine ⟨D, ?_⟩
  obtain ⟨hy', hD'⟩ := memberPt_spec D
  have hmem : memberPt D ∈ tMember f F y := by
    have : memberPt D ∈ tMember f F (memberPt D) := ⟨hy', rfl, rfl⟩
    rwa [← hD'] at this
  have := (P.pl_eq_iff _ _ hy' hy).2 hmem.2.1
  show (P.pl (memberPt D)).1 = t
  rw [this]; exact congrArg Subtype.val hpl

theorem infinite_members_bounded (E : ℕ)
    (hE : {t : P.Γ | IsClosed ({t} : Set P.Γ) ∧
      Stacks.EtaleCohomology.residueDegree P.gΓ t ≤ E}.Infinite) :
    {D : pTPencil f F | eOf P D ≤ E}.Infinite := by
  refine Set.Infinite.of_image (placeOf P) (hE.mono ?_)
  intro t ⟨ht, hle⟩
  obtain ⟨D, hD⟩ := exists_member_over hX hF P t ht
  exact ⟨D, by subst hD; exact hle, hD⟩

end Surj

section Pos

variable (hX : NPVar X k f) (hF : F.IsPencil f) (P : PencilCurve f F)
  (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F))

include hX hF

theorem degC_pos (hdom : IsDominant (P.curveMap c hc hcB)) : 0 < P.degC c hc hcB := by
  haveI := P.lft_curveMap c hc hcB
  haveI := P.isProper_curveMap c hc hcB
  haveI : IsProper (curveι c ≫ f) := inferInstance
  haveI : CharZero k := hX.charZero
  set g := P.curveMap c hc hcB with hg
  have hgcomp : g ≫ P.gΓ = curveι c ≫ f := P.curveMap_comp c hc hcB
  have hCdim := topologicalKrullDim_curveSch' c hc
  obtain ⟨hLQF, -⟩ := fibre_finite_of_dominant (curveι c ≫ f) P.gΓ g hgcomp hCdim P.dim_eq
  haveI := hLQF
  have hgen : g (genericPoint (curveSch c)) = genericPoint P.Γ :=
    Stacks.Divisors.base_genericPoint_of_isDominant g
  haveI : QuasiCompact g := inferInstance
  haveI : Nontrivial P.Γ := by
    obtain ⟨y1, hy1⟩ := KLOS.Pcore.exists_vertical hX F hF
    have hgenmax : coheight (genericPoint P.Γ) = 0 := by
      rw [Order.coheight_eq_zero]
      intro b hb
      exact (genericPoint_spec P.Γ).specializes (Set.mem_univ b)
    refine ⟨⟨(P.pl y1).1, genericPoint P.Γ, fun h => ?_⟩⟩
    have h1 : coheight (P.pl y1).1 = 1 := (P.pl y1).2
    rw [h, hgenmax] at h1
    exact absurd h1 (by decide)
  haveI : LocallyOfFiniteType (curveι c ≫ f) := inferInstance
  obtain ⟨t, -, -, -, hfin, hcard⟩ :=
    KLOS.Split.exists_split_point (fX := P.gΓ) (fY := curveι c ≫ f) (π := g) hgcomp hgen ⊤
      ⟨genericPoint P.Γ, trivial⟩
  have hsurj : Function.Surjective g.base := by
    have hd : DenseRange g.base := (isDominant_iff g).1 hdom
    have h2 : Set.range g.base = Set.univ := by
      rw [← g.isClosedMap.isClosed_range.closure_eq]; exact hd.closure_range
    intro x
    exact (Set.range_eq_univ.1 h2) x
  obtain ⟨z, hz⟩ := hsurj t
  have hpos : 0 < (g.base ⁻¹' {t}).ncard :=
    (Set.ncard_pos hfin).2 ⟨z, hz⟩
  have hfd : fieldDeg g hgen = degreeOver g := fieldDeg_eq_degreeOver g hgen
  rw [P.degC_of_dominant c hc hcB hdom, ← hfd, ← hcard]
  exact hpos

end Pos

end KLOS.Lift6410.RDG

end
