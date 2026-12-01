module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDefs
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

set_option maxSynthPendingDepth 3

/-!
# Ji S0: properness of p and q
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji.Abstract

variable {k : Type u} [Field k] {X P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {g : P ⟶ Spec (.of k)} {U : X.Opens} {φ : (U : Scheme.{u}) ⟶ P}

theorem isFinite_fromNormalization_graphHom [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] : IsFinite (graphHom hφ).fromNormalization := by
  have : IsProper (pullback.fst f g ≫ f) := inferInstance
  have hN : IsNagataScheme (pullback f g) :=
    isNagataScheme_of_locallyOfFiniteType_over_field k (pullback.fst f g ≫ f)
  exact isFinite_fromNormalization_of_locallyOfFiniteType (graphHom hφ) hN

/-- `fromNormalization : X' ⟶ X ×_k P` is finite (Stacks 03GR, Nagata base) and `fst`, `snd` are
base changes of the proper `g`, `f`; hence `p`, `q` are proper. -/
theorem isProper_graphNormP [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] : IsProper (graphNormP hφ) := by
  have := isFinite_fromNormalization_graphHom hφ
  have : IsProper (graphHom hφ).fromNormalization := inferInstance
  unfold graphNormP
  have : IsProper (pullback.fst f g) := inferInstance
  exact IsProper.stableUnderComposition.comp_mem _ _ ‹IsProper (graphHom hφ).fromNormalization› this

theorem isProper_graphNormQ [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] : IsProper (graphNormQ hφ) := by
  have := isFinite_fromNormalization_graphHom hφ
  have : IsProper (graphHom hφ).fromNormalization := inferInstance
  unfold graphNormQ
  have : IsProper (pullback.snd f g) := inferInstance
  exact IsProper.stableUnderComposition.comp_mem _ _ ‹IsProper (graphHom hφ).fromNormalization› this

/-- `(p, q) : X' ⟶ X ×_k P` is `fromNormalization`, hence finite. -/
theorem isFinite_graphNorm_lift [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})]
    (h : graphNormP hφ ≫ f = graphNormQ hφ ≫ g) :
    IsFinite (pullback.lift (graphNormP hφ) (graphNormQ hφ) h) := by
  have := isFinite_fromNormalization_graphHom hφ
  have e : pullback.lift (graphNormP hφ) (graphNormQ hφ) h = (graphHom hφ).fromNormalization := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; rfl
    · rw [pullback.lift_snd]; rfl
  rw [e]; exact this

end KLOS.Ji.Abstract

end
