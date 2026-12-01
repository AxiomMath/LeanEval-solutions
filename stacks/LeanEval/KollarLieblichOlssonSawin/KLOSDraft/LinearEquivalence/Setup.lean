module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ConstantField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ExistsNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup

set_option maxSynthPendingDepth 3

/-!
# The standing hypotheses of the linear-equivalence half (B)

`KLOS.NPVar X k`: `X` is a normal, integral, projective scheme over a field `k` of characteristic
zero, and `k` is algebraically closed in the function field `K(X)` (equivalently, in
characteristic zero, `X` is geometrically integral over `k`; book Gap G1). Every theorem of
chapters 6 and 8 is stated under `NPVar`.

The reduction `KLOS.exists_npVar` replaces the base field `K` of the LeanEval statement by the
field `k' = Γ(X, 𝒪_X)`, a finite extension of `K` (book Gap G12, proof of 1.4.3).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- The `k`-algebra structure on the function field induced by a morphism `X ⟶ Spec k`. -/
@[instance_reducible]
def functionFieldAlgebra {X : Scheme.{u}} [IrreducibleSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) : Algebra k X.functionField :=
  (((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp (f.appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra

/-- Normal projective variety over `k`, char 0, with `k` algebraically closed in `K(X)`. -/
structure NPVar (X : Scheme.{u}) (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) : Prop where
  charZero : CharZero k
  irreducible : IrreducibleSpace X
  normal : IsNormalScheme X
  proj : IsProjectiveHom f
  algClosed : letI := irreducible; letI := functionFieldAlgebra f
    ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField)

theorem NPVar.isIntegral {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (h : NPVar X k f) : IsIntegral X := by
  haveI := h.irreducible
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => (h.normal x).1
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem NPVar.isProper {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (h : NPVar X k f) : IsProper f :=
  isProper_of_isProjectiveHom h.proj

theorem NPVar.isLocallyNoetherian {X : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} (h : NPVar X k f) : IsLocallyNoetherian X :=
  isLocallyNoetherian_of_isProjectiveHom' h.proj

theorem NPVar.exists_dim {X : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} (h : NPVar X k f) : ∃ n : ℕ, topologicalKrullDim X = n := by
  haveI := h.irreducible
  haveI := h.isIntegral
  have hlt := topologicalKrullDim_lt_top_of_isProjectiveHom f h.proj
  have hne : topologicalKrullDim X ≠ ⊥ := by
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
    unfold topologicalKrullDim
    rw [Ne, Order.krullDim_eq_bot_iff]
    exact not_isEmpty_of_nonempty _
  generalize topologicalKrullDim X = d at hlt hne
  induction d using WithBot.recBotCoe with
  | bot => exact absurd rfl hne
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd hlt (lt_irrefl _)
    | coe n => exact ⟨n, rfl⟩

/-- **Reduction to `k' = Γ(X, 𝒪_X)`** (Gap G12). A normal irreducible projective scheme over a
field `K` of characteristic zero is an `NPVar` over a finite extension `k'` of `K`. -/
theorem exists_npVar (X : Scheme.{u}) (K : Type u) [Field K] [CharZero K] [IrreducibleSpace X]
    (norm_X : IsNormalScheme X) (f : X ⟶ Spec (.of K)) (proj_f : IsProjectiveHom f) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra K k') (f' : X ⟶ Spec (.of k')),
      Module.Finite K k' ∧ NPVar X k' f' := by
  haveI : IsIntegral X := isIntegral_of_isNormalScheme X norm_X
  haveI : IsProper f := isProper_of_isProjectiveHom proj_f
  have hΓ : IsField Γ(X, ⊤) := Scheme.isField_globalSections_of_isProper f
  letI kf : Field Γ(X, ⊤) := hΓ.toField
  letI alg : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have hfin := finite_constantField f
  have hcomp := comp_toSpecΓ_eq f
  refine ⟨Γ(X, ⊤), kf, alg, X.toSpecΓ, hfin, ?_⟩
  refine ⟨charZero_of_injective_algebraMap (algebraMap K Γ(X, ⊤)).injective, inferInstance,
    norm_X, isProjectiveHom_of_comp_field (algebraMap K Γ(X, ⊤)) X.toSpecΓ f hcomp proj_f, ?_⟩
  intro a ha
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hAlg : functionFieldAlgebra (X := X) (k := Γ(X, ⊤)) X.toSpecΓ =
      (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    change (X.presheaf.germ ⊤ (genericPoint X) trivial).hom
      (X.toSpecΓ.appTop.hom ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).inv.hom r)) =
        (X.presheaf.germ ⊤ (genericPoint X) trivial).hom r
    rw [Scheme.toSpecΓ_appTop]
    have h1 : (Scheme.ΓSpecIso Γ(X, ⊤)).hom.hom ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).inv.hom r) = r :=
      congrArg (fun g => g.hom r) (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(X, ⊤)))
    rw [h1]
  rw [hAlg] at ha ⊢
  obtain ⟨b, hb⟩ := exists_germ_eq_of_isAlgebraic norm_X hΓ a ha
  exact ⟨b, hb⟩

/-- Uncountability passes to finite extensions. -/
theorem uncountable_of_finite {K k' : Type u} [Field K] [Field k'] [Algebra K k']
    [Module.Finite K k'] [Uncountable K] : Uncountable k' :=
  (algebraMap K k').injective.uncountable

/-- Essential finite type over `ℚ` passes to finite extensions. -/
theorem essFiniteType_of_finite {K k' : Type u} [Field K] [Field k'] [Algebra K k']
    [Module.Finite K k'] [Algebra ℚ K] [Algebra ℚ k'] [IsScalarTower ℚ K k']
    (h : Algebra.EssFiniteType ℚ K) : Algebra.EssFiniteType ℚ k' := by
  haveI : Algebra.EssFiniteType K k' := inferInstance
  exact Algebra.EssFiniteType.comp ℚ K k'

/-- A homeomorphism preserves the topological Krull dimension. -/
theorem topologicalKrullDim_eq_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : X ≃ₜ Y) : topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq φ φ.isHomeomorph

end KLOS

end
