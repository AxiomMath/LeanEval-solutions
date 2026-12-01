module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection

set_option maxSynthPendingDepth 3

/-!
# Affine charts `𝔸ᵐ_k ⟶ ℙᵐ_k`

`chart k m : Spec k[x₁,…,x_m] ⟶ ℙᵐ_k = Proj k[X₀,…,X_m]` is the open immersion onto `D₊(X₀)`
(coordinates `x_j = X_j / X₀`).  It is dominant and not surjective for `m ≥ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {m : ℕ}

/-- The ring identification `k[x₁,…,x_m] ≃ k[X₀,…,X_m]_{(X₀)}` with `x_j ↦ X_j / X₀`. -/
def chartRingEquiv (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (Fin m) k ≃+*
      Stacks.ProjectiveChart.ChartRing k m 0 :=
  Stacks.ProjectiveChart.chartRingEquiv k 0

/-- The standard affine chart `D₊(X₀) ≅ 𝔸ᵐ ⊆ ℙᵐ`. -/
def chart (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin m) k)) ⟶ Pn k m :=
  Scheme.Spec.map (chartRingEquiv k m).symm.toCommRingCatIso.hom.op ≫
    AlgebraicGeometry.Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k m)
      (MvPolynomial.X 0) (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k m 0) Nat.one_pos

instance isOpenImmersion_chart : IsOpenImmersion (chart k m) := by
  unfold chart
  infer_instance

theorem toSpec_eq_projToSpecCoeff :
    Pn.toSpec k m = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k m := by
  unfold Pn.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine congrArg CommRingCat.ofHom (RingHom.ext fun r => ?_)
  have h := GradedRing.projZeroRingHom'_apply_coe
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k m)
    (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k 0) r)
  rw [SetLike.GradeZero.coe_algebraMap] at h
  exact h.symm

theorem chart_comp : chart k m ≫ Pn.toSpec k m =
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k))) := by
  rw [toSpec_eq_projToSpecCoeff]
  unfold chart
  rw [Category.assoc, Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff]
  erw [← Spec.map_comp]
  congr 1
  refine congrArg CommRingCat.ofHom (RingHom.ext fun r => ?_)
  have h : chartRingEquiv k m (MvPolynomial.C r) =
      Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway k m 0 r := by
    simp [chartRingEquiv, Stacks.ProjectiveChart.chartRingEquiv,
      Stacks.ProjectiveChart.chartRingEquivDeg0, Stacks.ProjectiveChart.chartHom]
    have e2 : (Stacks.ProjectiveChart.degreeZeroEquiv k m).symm r =
        algebraMap k (Stacks.ProjectiveChart.Deg0 k m) r := Subtype.ext rfl
    rw [e2]
    rfl
  change (chartRingEquiv k m).symm
    (Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway k m 0 r) = algebraMap k _ r
  rw [← h, RingEquiv.symm_apply_apply]
  rfl

theorem range_chart : Set.range (chart k m).base =
    (AlgebraicGeometry.Proj.basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k m)
      (MvPolynomial.X 0) : Set (Pn k m)) := by
  unfold chart
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (Scheme.Hom.surjective _), Set.image_univ]
  have := AlgebraicGeometry.Proj.opensRange_awayι
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k m)
    (MvPolynomial.X 0) (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k m 0) Nat.one_pos
  exact congrArg (fun U : (Pn k m).Opens => (U : Set (Pn k m))) this

theorem chart_not_surjective (hm : 1 ≤ m) : ¬ Function.Surjective (chart k m).base := by
  intro hs
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k 1 :=
    Stacks.ProjectiveChart.X_mem_degree_one k 0
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) :=
    ⟨Ideal.span {MvPolynomial.X 0}, Ideal.homogeneous_span _ _ (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, hX⟩)⟩
  have hI : I.toIdeal = Ideal.span {MvPolynomial.X 0} := rfl
  have hX1 : (MvPolynomial.X i1 : MvPolynomial (Fin (m + 1)) k) ∉ I := by
    intro h
    have h' : (MvPolynomial.X i1 : MvPolynomial (Fin (m + 1)) k) ∈ I.toIdeal :=
      HomogeneousIdeal.mem_iff.mp h
    rw [hI, Ideal.mem_span_singleton] at h'
    obtain ⟨q, hq⟩ := h'
    have := congrArg (MvPolynomial.eval (fun j : Fin (m + 1) => if j = 0 then (0 : k) else 1)) hq
    have h01 : (i1 : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [i1] at this
    simp [h01] at this
  let P : Pn k m :=
    { asHomogeneousIdeal := I
      isPrime := by
        rw [hI, Ideal.span_singleton_prime (MvPolynomial.X_prime).ne_zero]
        exact MvPolynomial.X_prime
      not_irrelevant_le := by
        intro h
        exact hX1 (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (Stacks.ProjectiveChart.X_mem_degree_one k i1))) }
  obtain ⟨x, hx⟩ := hs P
  have : P ∈ Set.range (chart k m).base := ⟨x, hx⟩
  rw [range_chart, SetLike.mem_coe, AlgebraicGeometry.Proj.mem_basicOpen] at this
  exact this (Ideal.subset_span rfl)

theorem chart_denseRange : DenseRange (chart k m).base := by
  have hirr : IrreducibleSpace (Pn k m) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.irreducibleSpace_proj k m
  have hopen : IsOpen (Set.range (chart k m).base) := (chart k m).isOpenEmbedding.isOpen_range
  refine IsOpen.dense hopen ⟨Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint k m, ?_⟩
  rw [range_chart]
  exact Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint_mem_basicOpen_X k m 0

/-- The chart composed with a `k`-algebra isomorphism `B ≅ k[x₁,…,x_m]`. -/
def chartOf {B : Type u} [CommRing B] [Algebra k B] (e : MvPolynomial (Fin m) k ≃ₐ[k] B) :
    Spec (CommRingCat.of B) ⟶ Pn k m :=
  Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ chart k m

section ChartOf

variable {B : Type u} [CommRing B] [Algebra k B] (e : MvPolynomial (Fin m) k ≃ₐ[k] B)

/-- The isomorphism `Spec B ≅ Spec k[x₁,…,x_m]` induced by `e`. -/
def chartOfIso : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) k)) :=
  Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

theorem chartOf_eq : chartOf e = (chartOfIso e).hom ≫ chart k m := rfl

instance isOpenImmersion_chartOf : IsOpenImmersion (chartOf e) := by
  rw [chartOf_eq]
  infer_instance

theorem chartOf_comp : chartOf e ≫ Pn.toSpec k m =
    Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [chartOf_eq, Category.assoc, chart_comp]
  show Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k))) = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (RingHom.ext fun r => (e.commutes r).symm ▸ rfl)

theorem range_chartOf : Set.range (chartOf e).base = Set.range (chart k m).base := by
  rw [chartOf_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (Scheme.Hom.surjective _), Set.image_univ]

theorem chartOf_not_surjective (hm : 1 ≤ m) : ¬ Function.Surjective (chartOf e).base := by
  intro h
  apply chart_not_surjective (k := k) hm
  rw [← Set.range_eq_univ] at h ⊢
  rwa [range_chartOf] at h

theorem chartOf_denseRange : DenseRange (chartOf e).base := by
  rw [DenseRange, range_chartOf]
  exact chart_denseRange (k := k) (m := m)

end ChartOf

end KLOS.Ji

end
