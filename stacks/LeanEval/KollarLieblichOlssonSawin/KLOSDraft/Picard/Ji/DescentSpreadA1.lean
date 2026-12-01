module

public import StacksFrontier.AlgebraicGeometry.Quot.C1746Private.NoetherianApproximation.ProjectiveImmersionStageModel
public import StacksFrontier.AlgebraicGeometry.AffineStageDescent.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.ClosedImmersion
public import Mathlib.RingTheory.EssentialFiniteness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA1Stage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA1Field

set_option maxSynthPendingDepth 3

/-!
# (A1) A closed subscheme of `ℙᴺ_k` is defined over a finitely generated subfield

EGA IV 8: the core spreading-out statement of `exists_spread_model` (`DescentSpread.lean`).
Stage model of a closed immersion `X ↪ ℙᴺ_k` over `k₀ = Frac A`, `A ⊆ k` a finitely generated
subring (`specAdjoinFinsetDiagram`, `AlgebraicGeometry.exists_projectiveStageModel`, Stacks 01ZM/01ZC,
`AlgebraicGeometry.exists_isClosedImmersion_baseChange_of_isLimit`, Stacks 01ZP).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

/-- **(A1)** Let `j : X ↪ ℙᴺ_k` be a closed immersion over `k` with `X` of finite presentation over
the field `k` of characteristic zero.  Then there is a subfield-like `k₀ → k` (`Algebra k₀ k`),
essentially of finite type over `ℚ`, a scheme `X₀` of finite presentation over `k₀`, and a closed
immersion `j₀ : X₀ ↪ ℙᴺ_{k₀}` whose base change to `k` is `j` (`g : X ⟶ X₀` exhibits `X = X₀ ⊗ k`,
and `g ≫ j₀ = j ≫ (ℙᴺ_k ⟶ ℙᴺ_{k₀})`). -/
theorem exists_closedImmersion_stage {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (hf : FinitePresentation f) (N : ℕ)
    (j : X ⟶ projectiveSpaceOver N (Spec (.of k)))
    (hj : j ≫ pullback.fst (terminal.from (Spec (.of k)))
      (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f) [IsClosedImmersion j] :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (g : X ⟶ X₀)
      (j₀ : X₀ ⟶ projectiveSpaceOver N (Spec (.of k₀))),
      FinitePresentation f₀ ∧
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ∧
      j₀ ≫ pullback.fst (terminal.from (Spec (.of k₀)))
        (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f₀ ∧
      g ≫ j₀ = j ≫ projectiveSpaceOverMap N (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) ∧
      IsClosedImmersion j₀ := by
  classical
  let D := specAdjoinFinsetDiagram k
  let c := specAdjoinFinsetCone k
  have hc : IsLimit c := isLimit_specAdjoinFinsetCone k
  have hjc : IsClosedImmersion (show X ⟶ projectiveSpaceOver N c.pt from j) := ‹_›
  obtain ⟨i, Xi, fi, g, ji, hfi, hpb, hji, hgj, hcl⟩ :=
    exists_projectiveStageModel_isClosedImmersion D c f N j hj hc hf
  let A := Algebra.adjoin ℤ ((i.unop : Finset k) : Set k)
  have := finiteType_adjoinFinset_int k i.unop
  let K := FractionRing A
  letI : Algebra K k := FractionRing.liftAlgebra A k
  have hchar : CharZero K := (algebraMap K k).charZero
  let p : Spec (CommRingCat.of K) ⟶ D.obj i :=
    Spec.map (CommRingCat.ofHom (algebraMap A K))
  let q : Spec (.of k) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K k))
  have hqp : q ≫ p = c.π.app i := by
    show Spec.map (CommRingCat.ofHom (algebraMap K k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A K)) =
      Spec.map (CommRingCat.ofHom (algebraMap A k))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (IsScalarTower.algebraMap_apply A K k x).symm)
  obtain ⟨X₀, f₀, g₀, j₀, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_closedImmersion_model_baseChange N fi ji hji hfi p q f g j hj
      (by rw [hqp]; exact hpb) (by rw [hqp]; exact hgj)
  exact ⟨K, inferInstance, inferInstance, hchar, essFiniteType_rat_of_isFractionRing A K,
    X₀, f₀, g₀, j₀, h₁, h₂, h₃, h₄, h₅⟩

end KLOS.Ji

end
