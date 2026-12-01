module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.FibreDegreeAdditive
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffinePoint

set_option maxSynthPendingDepth 3

/-!
# Quasi-compactness of the degree components of the Picard scheme (any field)

Copies of the `[IsSepClosed k]` statements of `DegreeComponentProper.lean` whose proofs only use
the Abel map and the Hilbert scheme, plus rational points of every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

include σ hσ in
/-- **The Abel map `γ_g : Hilb^g_{X/k} ⟶ Pic^g_{X/k}` is surjective** (any field). -/
theorem exists_surjective_abelMap_genus' :
    ∃ (H : BigFppfOver B (Spec (.of k)) hk)
      (γ : H ⟶ picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))),
      Surjective (B.inclusion.map γ.left) ∧ IsProper (B.inclusion.map H.hom) ∧
        IrreducibleSpace (B.inclusion.obj H.left) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk f
  refine ⟨H, Stacks.AbelMap.abelMap B hX hk f
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ (genus (B.inclusion.map f))) H hH
    (degreeComponentRepresentableBy B hX hk f σ hσ _),
    Stacks.AbelMap.surjective_abelMap B hX hk f σ hσ
      (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ (genus (B.inclusion.map f))) H hH
      (degreeComponentRepresentableBy B hX hk f σ hσ _) le_rfl,
    (Stacks.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k
      (B.inclusion.map f) _ _ hH).2, ?_⟩
  have := (Stacks.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve k
    (B.inclusion.map f) _ _ hH).1
  exact inferInstanceAs (IrreducibleSpace (Over.mk (B.inclusion.map H.hom)).left)

include σ hσ in
/-- **`Pic^g_{X/k}` is universally closed over `k`, quasi-compact and irreducible** (any field). -/
theorem universallyClosed_picardSchemeDegreeComponent_genus' :
    UniversallyClosed (B.inclusion.map
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom) ∧
      CompactSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left) ∧
      IrreducibleSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left) := by
  obtain ⟨H, γ, hγ, hHp, hHi⟩ := exists_surjective_abelMap_genus' B hX hk f σ hσ
  have hw : B.inclusion.map γ.left ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom =
      B.inclusion.map H.hom := by
    rw [← Functor.map_comp, Over.w]
  have hUC : UniversallyClosed (B.inclusion.map γ.left ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom) := by
    rw [hw]; infer_instance
  haveI : CompactSpace (B.inclusion.obj (B.obj hk)) := inferInstanceAs (CompactSpace (Spec (.of k)))
  haveI : CompactSpace (B.inclusion.obj H.left) :=
    QuasiCompact.compactSpace_of_compactSpace (B.inclusion.map H.hom)
  haveI := hγ
  exact ⟨UniversallyClosed.of_comp_surjective (B.inclusion.map γ.left) _,
    (B.inclusion.map γ.left).surjective.compactSpace (B.inclusion.map γ.left).continuous,
    (B.inclusion.map γ.left).surjective.irreducibleSpace (B.inclusion.map γ.left).continuous⟩

theorem curveFibreDegree_add (T : BigFppfOver B (Spec (.of k)) hk)
    (a b : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    curveFibreDegree B hX hk f σ hσ T (a + b) t =
      curveFibreDegree B hX hk f σ hσ T a t + curveFibreDegree B hX hk f σ hσ T b t :=
  fibreDegree_add B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T a b t

theorem curveFibreDegree_neg (T : BigFppfOver B (Spec (.of k)) hk)
    (a : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    curveFibreDegree B hX hk f σ hσ T (-a) t = - curveFibreDegree B hX hk f σ hσ T a t :=
  fibreDegree_neg B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T a t

theorem curveFibreDegree_zero (T : BigFppfOver B (Spec (.of k)) hk)
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    curveFibreDegree B hX hk f σ hσ T 0 t = 0 :=
  fibreDegree_zero B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T t

include σ hσ in
/-- There is a `k`-rational point of the Picard functor of every degree. -/
theorem exists_mem_curveDegreeSubfunctor (e : ℤ) :
    ∃ c : (picardFunctor B hX hk f).obj (op (baseObj B hk)),
      c ∈ (curveDegreeSubfunctor B hX hk f σ hσ e).obj (op (baseObj B hk)) := by
  obtain ⟨c1, hc1⟩ := exists_mem_curveDegreeSubfunctor_one' B hX hk f σ hσ
  induction e using Int.induction_on with
  | zero => exact ⟨0, fun t => curveFibreDegree_zero B hX hk f σ hσ _ t⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + c1, fun t => ?_⟩
    have h1 : curveFibreDegree B hX hk f σ hσ _ c t = n := hc t
    have h2 : curveFibreDegree B hX hk f σ hσ _ c1 t = 1 := hc1 t
    change curveFibreDegree B hX hk f σ hσ _ (c + c1) t = _
    rw [curveFibreDegree_add, h1, h2]
  | pred n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c - c1, fun t => ?_⟩
    have h1 : curveFibreDegree B hX hk f σ hσ _ c t = -n := hc t
    have h2 : curveFibreDegree B hX hk f σ hσ _ c1 t = 1 := hc1 t
    change curveFibreDegree B hX hk f σ hσ _ (c - c1) t = _
    rw [sub_eq_add_neg, curveFibreDegree_add, curveFibreDegree_neg, h1, h2]
    ring

include σ hσ in
/-- **`Pic^0_{X/k}` is isomorphic to `Pic^d_{X/k}`** for every `d`, by translation by a rational
point of degree `d`. -/
theorem nonempty_picardSchemeDegreeComponent_zero_iso (d : ℤ) :
    Nonempty (picardSchemeDegreeComponent B hX hk f σ hσ 0 ≅
      picardSchemeDegreeComponent B hX hk f σ hσ d) := by
  obtain ⟨c, hc⟩ := exists_mem_curveDegreeSubfunctor B hX hk f σ hσ d
  exact ⟨picardSchemeDegreeComponentTranslate B hX hk f σ hσ c hc 0 d (zero_add _).symm⟩

include σ hσ in
/-- **`Pic^0_{X/k}` is universally closed over `k`, quasi-compact and irreducible** (any field). -/
theorem universallyClosed_picardSchemeDegreeComponent_zero' :
    UniversallyClosed (B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ 0).hom) ∧
      CompactSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left) ∧
      IrreducibleSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left) := by
  obtain ⟨e⟩ := nonempty_picardSchemeDegreeComponent_zero_iso B hX hk f σ hσ
    (genus (B.inclusion.map f))
  obtain ⟨h1, h2, h3⟩ := universallyClosed_picardSchemeDegreeComponent_genus' B hX hk f σ hσ
  let e' : B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left ≅
      B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left :=
    (Over.forget _ ⋙ B.inclusion).mapIso e
  have hw : e'.hom ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom =
      B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ 0).hom := by
    change B.inclusion.map e.hom.left ≫ _ = _
    rw [← Functor.map_comp, Over.w]
  refine ⟨?_, e'.inv.homeomorph.compactSpace, ?_⟩
  · rw [← hw]; infer_instance
  · exact e'.inv.surjective.irreducibleSpace e'.inv.continuous

end KLOS.MordellWeil.Jacobian.PicDescent

end
