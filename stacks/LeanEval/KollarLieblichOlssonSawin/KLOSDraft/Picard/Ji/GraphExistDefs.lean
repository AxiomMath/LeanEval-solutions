module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

set_option maxSynthPendingDepth 3

/-!
# Ji, S0: abstract normalised graph closure (definitions)

Abstract setting for `KLOS.Ji.exists_graphClosure'`: `f : X ⟶ Spec k`, `g : P ⟶ Spec k`, an open
`U ⊆ X` and a `k`-morphism `φ : U ⟶ P`.  The graph `h = (ι, φ) : U ⟶ X ×_k P` and
`X' = h.normalization` (normalisation of `X ×_k P` in `U`), with `p = fromNormalization ≫ fst`,
`q = fromNormalization ≫ snd`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji.Abstract

variable {k : Type u} [Field k] {X P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {g : P ⟶ Spec (.of k)} {U : X.Opens} {φ : (U : Scheme.{u}) ⟶ P}

/-- The graph morphism `(ι, φ) : U ⟶ X ×_k P`. -/
def graphHom (hφ : U.ι ≫ f = φ ≫ g) : (U : Scheme.{u}) ⟶ pullback f g :=
  pullback.lift U.ι φ hφ

section Basic

theorem compactSpace_of_proper (f : X ⟶ Spec (.of k)) [IsProper f] : CompactSpace X := by
  have : CompactSpace (Spec (.of k)) := inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace f

theorem isLocallyNoetherian_of_proper (f : X ⟶ Spec (.of k)) [IsProper f] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

theorem noetherianSpace_of_proper (f : X ⟶ Spec (.of k)) [IsProper f] :
    TopologicalSpace.NoetherianSpace X := by
  haveI := compactSpace_of_proper f
  haveI := isLocallyNoetherian_of_proper f
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  infer_instance

theorem compactSpace_opens (f : X ⟶ Spec (.of k)) [IsProper f] (U : X.Opens) :
    CompactSpace (U : Scheme.{u}) := by
  haveI := noetherianSpace_of_proper f
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

theorem quasiSeparatedSpace_pullback (f : X ⟶ Spec (.of k)) (g : P ⟶ Spec (.of k))
    [IsProper f] [IsProper g] : QuasiSeparatedSpace (pullback f g : Scheme.{u}) := by
  have : QuasiSeparated (pullback.fst f g ≫ f) := inferInstance
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst f g ≫ f)

variable [IsProper f] [IsProper g]

instance quasiCompact_graphHom (hφ : U.ι ≫ f = φ ≫ g) : QuasiCompact (graphHom hφ) := by
  haveI := compactSpace_opens f U
  haveI := quasiSeparatedSpace_pullback f g
  infer_instance

instance quasiSeparated_graphHom (hφ : U.ι ≫ f = φ ≫ g) : QuasiSeparated (graphHom hφ) := by
  have : QuasiSeparated (graphHom hφ ≫ (pullback.fst f g ≫ f)) := by
    have : graphHom hφ ≫ (pullback.fst f g ≫ f) = U.ι ≫ f := by rw [← Category.assoc]; unfold graphHom; rw [pullback.lift_fst]
    rw [this]; infer_instance
  exact QuasiSeparated.of_comp _ (pullback.fst f g ≫ f)

instance locallyOfFiniteType_graphHom (hφ : U.ι ≫ f = φ ≫ g) :
    LocallyOfFiniteType (graphHom hφ) := by
  have : LocallyOfFiniteType (graphHom hφ ≫ (pullback.fst f g ≫ f)) := by
    have : graphHom hφ ≫ (pullback.fst f g ≫ f) = U.ι ≫ f := by rw [← Category.assoc]; unfold graphHom; rw [pullback.lift_fst]
    rw [this]; infer_instance
  exact locallyOfFiniteType_of_comp _ (pullback.fst f g ≫ f)

end Basic

/-- The normalised graph closure `X'`: normalisation of `X ×_k P` in `U`. -/
def graphNorm (hφ : U.ι ≫ f = φ ≫ g) [QuasiCompact (graphHom hφ)]
    [QuasiSeparated (graphHom hφ)] : Scheme.{u} :=
  (graphHom hφ).normalization

/-- `p : X' ⟶ X`. -/
def graphNormP (hφ : U.ι ≫ f = φ ≫ g) [QuasiCompact (graphHom hφ)]
    [QuasiSeparated (graphHom hφ)] : graphNorm hφ ⟶ X :=
  (graphHom hφ).fromNormalization ≫ pullback.fst f g

/-- `q : X' ⟶ P`. -/
def graphNormQ (hφ : U.ι ≫ f = φ ≫ g) [QuasiCompact (graphHom hφ)]
    [QuasiSeparated (graphHom hφ)] : graphNorm hφ ⟶ P :=
  (graphHom hφ).fromNormalization ≫ pullback.snd f g

theorem graphNormQ_comp (hφ : U.ι ≫ f = φ ≫ g) [QuasiCompact (graphHom hφ)]
    [QuasiSeparated (graphHom hφ)] : graphNormQ hφ ≫ g = graphNormP hφ ≫ f := by
  unfold graphNormQ graphNormP
  exact (by rw [Category.assoc, Category.assoc, pullback.condition] :
    ((graphHom hφ).fromNormalization ≫ pullback.snd f g) ≫ g =
      ((graphHom hφ).fromNormalization ≫ pullback.fst f g) ≫ f)

end KLOS.Ji.Abstract

end
