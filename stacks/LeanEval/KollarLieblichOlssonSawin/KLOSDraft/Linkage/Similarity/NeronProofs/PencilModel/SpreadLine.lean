module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Chart

set_option maxSynthPendingDepth 3

/-!
# The affine line over a field, base change `𝔸¹_K ⟶ 𝔸¹_k`, and the chart `𝔸¹_k ⊂ ℙ¹_k`

Toolkit for the spreading-out step of `exists_kModel` (`LeafA.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

/-- The affine line `𝔸¹_R` over a field. -/
abbrev Line (R : Type u) [Field R] : Scheme.{u} := 𝔸(PUnit.{u+1}; Spec (.of R))

/-- The structure morphism `𝔸¹_R ⟶ Spec R`. -/
abbrev Line.toSpec (R : Type u) [Field R] : Line R ⟶ Spec (.of R) :=
  𝔸(PUnit.{u+1}; Spec (.of R)) ↘ Spec (.of R)

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The base change map `𝔸¹_K ⟶ 𝔸¹_k`. -/
def lineBC : Line K ⟶ Line k := AffineSpace.map PUnit.{u+1} (KLOS.Descent.specExt k K)

theorem lineBC_isPullback :
    IsPullback (lineBC k K) (Line.toSpec K) (Line.toSpec k) (KLOS.Descent.specExt k K) :=
  AffineSpace.isPullback_map _

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `𝔸¹_k ≅ Spec k[X]`, over `Spec k`. -/
def lineIso (k : Type u) [Field k] : Line k ≅ Stacks.Chow.specPolynomial k :=
  AffineSpace.SpecIso PUnit.{u+1} (.of k) ≪≫
    Scheme.Spec.mapIso (MvPolynomial.pUnitAlgEquiv k).symm.toRingEquiv.toCommRingCatIso.op

theorem lineIso_inv_toSpec (k : Type u) [Field k] :
    (lineIso k).inv ≫ Line.toSpec k = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  unfold lineIso
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
    Category.assoc]
  erw [AffineSpace.SpecIso_inv_over]
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  simp

/-- The point of `ℙ¹_k` given by the homogeneous prime `(X 0)`; it is not in `D₊(X 0)`. -/
theorem exists_not_mem_basicOpen (k : Type u) [Field k] :
    ∃ x : P1 k, x ∉ AlgebraicGeometry.Proj.basicOpen
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1) (MvPolynomial.X 0) := by
  have hX1 : ¬ (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)} := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : k) else 1)) hg
    simp at this
  have hhom : Ideal.IsHomogeneous (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1)
      (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)}) := by
    apply Ideal.homogeneous_span
    rintro x rfl
    exact ⟨1, Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k 1 0⟩
  have hprime : (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_prime (i := (0 : Fin 2))).ne_zero).mpr
      MvPolynomial.X_prime
  have hirr : ¬ HomogeneousIdeal.irrelevant (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1)
      ≤ ⟨_, hhom⟩ := by
    intro h
    apply hX1
    apply h
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne _ (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k 1 1)
        (by norm_num)]
  refine ⟨⟨⟨_, hhom⟩, hprime, hirr⟩, ?_⟩
  exact fun h => h (Ideal.subset_span rfl)

/-- `𝔸¹_k` is a dense open chart of `ℙ¹_k` (compatible with the structure maps), missing `∞`. -/
theorem exists_lineChart : ∃ jA : Line k ⟶ P1 k, IsOpenImmersion jA ∧
    jA ≫ P1.toSpec k = Line.toSpec k ∧ ¬ Function.Surjective jA.base := by
  refine ⟨(lineIso k).hom ≫ Stacks.Curves.InseparableGenus.lineChart k, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, KLOS.Neron.Spec.lineChart_comp, ← lineIso_inv_toSpec, Iso.hom_inv_id_assoc]
  · intro h
    obtain ⟨x, hx⟩ := exists_not_mem_basicOpen k
    obtain ⟨y, rfl⟩ := h x
    apply hx
    rw [← Proj.opensRange_awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1)
      (MvPolynomial.X 0) (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k 1 0) Nat.one_pos]
    exact ⟨_, rfl⟩

/-- The open immersion `𝔸¹_k ⟶ ℙ¹_k`. -/
def lineChart : Line k ⟶ P1 k := (exists_lineChart k).choose

instance : IsOpenImmersion (lineChart k) := (exists_lineChart k).choose_spec.1

theorem lineChart_toSpec : lineChart k ≫ P1.toSpec k = Line.toSpec k :=
  (exists_lineChart k).choose_spec.2.1

theorem lineChart_not_surjective : ¬ Function.Surjective (lineChart k).base :=
  (exists_lineChart k).choose_spec.2.2

/-- `f : X ⟶ Y` is smooth of relative dimension `n` over the open `Ω ⊆ Y`. -/
def SmoothOver (n : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) (Ω : Y.Opens) : Prop :=
  SmoothOfRelativeDimension n ((f ⁻¹ᵁ Ω).ι ≫ f)

/-- All geometric fibres of `f : X ⟶ Y` over points of the open `Ω ⊆ Y` are connected (in
particular nonempty). -/
def ConnOver {X Y : Scheme.{u}} (f : X ⟶ Y) (Ω : Y.Opens) : Prop :=
  ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Y), (∀ x, y.base x ∈ Ω) →
    ConnectedSpace (pullback f y : Scheme.{u})

variable {k K}

/-- The `R`-rational point `t` of `𝔸¹_R`. -/
def ratLine (R : Type u) [Field R] (t : R) : Spec (.of R) ⟶ Line R :=
  AffineSpace.homOfVector (𝟙 _) (fun _ => algebraMapΓ (𝟙 (Spec (.of R))) t)

@[reassoc (attr := simp)]
theorem ratLine_toSpec (R : Type u) [Field R] (t : R) : ratLine R t ≫ Line.toSpec R = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

theorem ratLine_appTop_coord (R : Type u) [Field R] (t : R) :
    (ratLine R t).appTop (AffineSpace.coord (Spec (.of R)) PUnit.unit) =
      algebraMapΓ (𝟙 (Spec (.of R))) t :=
  AffineSpace.homOfVector_appTop_coord _ _ _

end KLOS.Lsim

end
