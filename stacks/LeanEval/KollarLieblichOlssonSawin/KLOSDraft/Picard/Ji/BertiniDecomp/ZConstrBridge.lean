module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.PolyBridge
public import Mathlib.Topology.Constructible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.MixedFamily
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.NormalFibreBridge

set_option maxSynthPendingDepth 3

/-!
# Constructible subsets of `𝔸ⁿ` and `IsZConstr`

For a finite dimensional `k`-space `T` with a basis `b` indexed by `ι`, the set of `t ∈ T` whose
coordinate vector `b.repr t` (a `k`-rational point of `𝔸(ι; Spec k)`) lies in a constructible
subset `C` of `𝔸(ι; Spec k)` is `IsZConstr` (a Boolean combination of polynomial zero sets).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Bertini KLOS.Lsim.Avoid

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- Zero sets of polynomials in the coordinates of an arbitrary basis are `IsZConstr`. -/
theorem isZConstr_zero_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k T)
    (P : MvPolynomial ι k) :
    IsZConstr (k := k) {t : T | MvPolynomial.eval (fun i => b.repr t i) P = 0} := by
  classical
  let B := Module.finBasis k T
  let A : ι → MvPolynomial (Fin (Module.finrank k T)) k :=
    fun i => ∑ m, MvPolynomial.C (b.repr (B m) i) * MvPolynomial.X m
  have hA : ∀ (t : T) i, MvPolynomial.eval (coords (k := k) t) (A i) = b.repr t i := by
    intro t i
    have h := congrArg (fun v => b.repr v i) (B.sum_repr t)
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    simpa [A, coords, B, mul_comm] using h
  have := IsZConstr.zero (k := k) (T := T) (MvPolynomial.bind₁ A P)
  have h2 : ∀ t : T, MvPolynomial.eval (coords (k := k) t) (MvPolynomial.bind₁ A P) =
      MvPolynomial.eval (fun i => b.repr t i) P := by
    intro t
    have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) (coords (k := k) t) A P
    show MvPolynomial.eval₂Hom (RingHom.id k) (coords (k := k) t) (MvPolynomial.bind₁ A P) = _
    rw [h]
    show MvPolynomial.eval₂Hom (RingHom.id k) (fun i => MvPolynomial.eval (coords (k := k) t) (A i)) P = _
    have : (fun i => MvPolynomial.eval (coords (k := k) t) (A i)) = fun i => b.repr t i :=
      funext (hA t)
    rw [this]; rfl
  simpa only [h2] using this

theorem isZConstr_finset_iInter {ι : Type*} (s : Finset ι) (S : ι → Set T)
    (h : ∀ i ∈ s, IsZConstr (k := k) (S i)) : IsZConstr (k := k) (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsZConstr.univ
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self _ _)).inter
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A nonzero vector: the complement of the common zero set of the coordinates. -/
theorem isZConstr_ne_zero : IsZConstr (k := k) {t : T | t ≠ 0} := by
  classical
  have h := isZConstr_finset_iInter (k := k) (T := T) Finset.univ
    (fun i : Fin (Module.finrank k T) =>
      {t : T | MvPolynomial.eval (coords (k := k) t) (MvPolynomial.X i) = 0})
    (fun i _ => IsZConstr.zero _)
  convert h.compl using 1
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, Finset.mem_univ,
    forall_true_left, MvPolynomial.eval_X]
  constructor
  · intro ht hall
    apply ht
    apply (Module.finBasis k T).repr.injective
    ext j
    simpa [coords] using hall j
  · intro hall ht
    apply hall
    intro i
    simp [ht, coords]

/-- **Constructible subsets of `𝔸ⁿ` have `IsZConstr` sets of rational points.** -/
theorem isZConstr_preimage_ratPoint {ι : Type u} [Fintype ι] (b : Module.Basis ι k T)
    (p0 : Spec (.of k)) {C : Set (𝔸(ι; Spec (.of k)))} (hC : Topology.IsConstructible C) :
    IsZConstr (k := k) {t : T | ratPoint (fun i => b.repr t i) p0 ∈ C} := by
  induction hC using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    classical
    let e := AffineSpace.SpecIso ι (.of k)
    let h := Scheme.homeoOfIso e
    have hcl : IsClosed (h '' Uᶜ) := h.isClosedMap _ hU.isClosed_compl
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hcl
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
    have hp0 : PrimeSpectrum.asIdeal (R := k) p0 = ⊥ :=
      @Ideal.eq_bot_of_prime k _ (PrimeSpectrum.asIdeal (R := k) p0)
        (PrimeSpectrum.isPrime (R := k) p0)
    have key : ∀ a : ι → k, ratPoint a p0 ∈ U ↔ ¬ ∀ g ∈ s, MvPolynomial.eval a g = 0 := by
      intro a
      have hk : h (ratPoint a p0) = (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p0 := by
        rw [ratPoint_eq_specMap_eval]
        show e.hom.base (e.inv.base ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))).base p0)) = _
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
        rfl
      have h1 : ratPoint a p0 ∈ U ↔ h (ratPoint a p0) ∉ h '' Uᶜ := by
        rw [h.injective.mem_set_image]; simp
      rw [h1, hI, hk]
      refine not_congr ?_
      have h2 : (↑I : Set (MvPolynomial ι k)) ⊆
          (PrimeSpectrum.asIdeal ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p0)) ↔
          ∀ g ∈ s, MvPolynomial.eval a g = 0 := by
        have h3 : (PrimeSpectrum.asIdeal ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p0))
            = RingHom.ker (MvPolynomial.eval a) := by
          show Ideal.comap _ _ = _
          rw [hp0]; rfl
        rw [h3]
        change I ≤ _ ↔ _
        rw [← hs, Ideal.span_le]
        exact Iff.rfl
      exact h2
    have : {t : T | ratPoint (fun i => b.repr t i) p0 ∈ U} =
        (⋂ g ∈ s, {t : T | MvPolynomial.eval (fun i => b.repr t i) g = 0})ᶜ := by
      ext t
      simp [key]
    rw [this]
    exact (isZConstr_finset_iInter s _ fun g _ => isZConstr_zero_basis b g).compl
  | union s hs t ht ihs iht =>
    have := ihs.union iht
    exact this
  | compl s hs ih =>
    exact ih.compl

/-- Open subsets of a Noetherian space are constructible. -/
theorem isConstructible_of_isOpen_noetherian {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.NoetherianSpace Y] {U : Set Y} (hU : IsOpen U) :
    Topology.IsConstructible U :=
  Stacks.Compactification.isConstructible_of_isOpen_of_isCompact hU
    (TopologicalSpace.NoetherianSpace.isCompact _)

section Tuple

open KLOS.Lsim.Dense.GeomIrred.Mixed KLOS.Bertini.Tuple Stacks.Chow Stacks.Ample

/-- Over an algebraically closed field, a closed subscheme is geometrically irreducible iff its
support is irreducible. -/
theorem gi_iff_isIrreducible [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (D : X.IdealSheafData) : GI f D ↔ IsIrreducible (D.support : Set X) := by
  refine ⟨GI.isIrreducible, fun h => ?_⟩
  have e := D.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  haveI : IrreducibleSpace (Set.range D.subschemeι) := by
    have := Subtype.irreducibleSpace (X := X) (s := Set.range D.subschemeι)
      (by rw [Scheme.IdealSheafData.range_subschemeι]; exact h)
    exact this
  haveI : IrreducibleSpace D.subscheme := e.irreducibleSpace_iff.2 inferInstance
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {c : ℕ} (L : Fin c → X.Modules)
  [∀ i, IsInvertibleModule X (L i)] (V : ∀ i, KLOS.Bertini.LinSys f (L i)) [∀ i, FiniteDimensional k (V i)]

/-- **Constructibility of the reducible complete-intersection locus (tuple version).**
For `f` proper over an algebraically closed field, the set of tuples `s ∈ ∏ V i` whose common
zero locus `⋂ Z(sᵢ)` is not irreducible is `IsZConstr`.  Proof: the universal family
`univMap` is proper of finite presentation, so its geometrically irreducible fibre locus is
constructible; pull back along the rational points. -/
theorem isZConstr_not_irreducible_tuple [IsAlgClosed k] [IsProper f] :
    IsZConstr (k := k) {s : ∀ i, V i |
      ¬ IsIrreducible (⋂ i, zeroLocus (L i) (sec (s i)) : Set X)} := by
  classical
  haveI : Fintype (Idx f L V) := Fintype.ofFinite _
  have hfp := finitePresentation_univMap f L V
  haveI := hfp.1
  haveI : LocallyOfFiniteType (univMap f L V) := inferInstance
  haveI : UniversallyClosed (univMap f L V) := inferInstance
  have hloc := isLocallyConstructible_geometricallyIrreducible_fiber (univMap f L V) hfp
  have hc : Topology.IsConstructible
      {y : ParamSpace f L V | GeometricallyIrreducible ((univMap f L V).fiberToSpecResidueField y)} :=
    hloc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  obtain ⟨p0⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  have h := isZConstr_preimage_ratPoint (tupleBasis f L V) p0 hc.compl
  convert h using 2
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
  rw [tupleBasis_repr_fun]
  have e : ratPoint (tupleCoords f L V s) p0 = tuplePoint f L V s p0 := rfl
  rw [e, geometricallyIrreducible_fiber_iff, gi_iff_isIrreducible, support_tupleIdealD]

theorem tupleIdealD_fin_one (L : Fin 1 → X.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    tupleIdealD L s = zeroSchemeOfSection X (L 0) (s 0) := by
  simp [tupleIdealD, Finset.univ_unique]

/-- **Leaf D1c(i-a) (constructibility of the irreducible locus).**  For `k` algebraically closed
and `f` proper, there is a locally constructible `S ⊆ 𝔸(V; X) = X × V` such that for every closed
point `x` and `w ∈ V`, `(x, w) ∈ S` iff the zero locus of `w` is irreducible.  It is the preimage
under `totalToParam` of the geometrically irreducible fibre locus of the universal family
`univMap`, which is constructible by `isLocallyConstructible_geometricallyIrreducible_fiber`. -/
theorem exists_locus_irreducible_incidence [IsAlgClosed k] [IsProper f]
    {L₁ : X.Modules} [IsInvertibleModule X L₁] (V₁ : KLOS.Bertini.LinSys f L₁) [FiniteDimensional k V₁] :
    ∃ S : Set (TotalSpace f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)),
      Topology.IsLocallyConstructible S ∧
      ∀ (x : X) (w : V₁),
        tupleSection f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁) (fun _ => w) x ∈ S ↔
          IsIrreducible (locus w) := by
  classical
  haveI : Fintype (Idx f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)) :=
    Fintype.ofFinite _
  have hfp := finitePresentation_univMap f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)
  haveI := hfp.1
  haveI : LocallyOfFiniteType (univMap f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)) :=
    inferInstance
  haveI : UniversallyClosed
      (univMap f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)) := inferInstance
  have hloc := isLocallyConstructible_geometricallyIrreducible_fiber _ hfp
  have hc := hloc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  haveI : QuasiCompact (totalToParam f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (AffineSpace.isPullback_map (n := Idx f (fun _ : Fin 1 => L₁)
        (fun _ : Fin 1 => V₁)) f).flip inferInstance
  refine ⟨_, (Scheme.Hom.isConstructible_preimage
    (totalToParam f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)) hc).isLocallyConstructible, fun x w => ?_⟩
  obtain ⟨p0⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  have hx : f x = p0 := Subsingleton.elim _ _
  have e : totalToParam f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁)
      (tupleSection f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁) (fun _ => w) x) =
      tuplePoint f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁) (fun _ => w) p0 := by
    rw [← hx]
    have h := congrArg (fun g : X ⟶ ParamSpace f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁) => g x)
      (tupleSection_comm f (fun _ : Fin 1 => L₁) (fun _ : Fin 1 => V₁) (fun _ => w))
    simpa only [Scheme.Hom.comp_apply] using h
  rw [Set.mem_preimage, e, Set.mem_setOf_eq]
  rw [geometricallyIrreducible_fiber_iff, gi_iff_isIrreducible, support_tupleIdealD]
  rw [Set.iInter_const]; rfl

end Tuple

end KLOS.Ji

end
