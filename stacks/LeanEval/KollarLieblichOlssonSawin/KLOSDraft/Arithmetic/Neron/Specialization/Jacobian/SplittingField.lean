module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes

set_option maxSynthPendingDepth 3

/-!
# Helpers for JD-a: a point of the generic fibre over a finite extension

A nonempty scheme `X` locally of finite type over a field `K` has a closed point, whose residue
field is a finite extension of `K` (Jacobson property + Zariski's lemma).  Applied to the base
change of `T` to `Spec Frac A`, which is nonempty since the fibres of `π` are connected.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.SplittingField

theorem exists_finite_point {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType s] [Nonempty X] :
    ∃ (x : X) (φ : K →+* X.residueField x), φ.Finite ∧
      X.fromSpecResidueField x ≫ s = Spec.map (CommRingCat.ofHom φ) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, hx⟩ : ∃ x : X, IsClosed {x} := by
    have h1 := JacobsonSpace.closure_inter_closedPoints (X := X) (Z := Set.univ) isClosed_univ
    by_contra hne
    push Not at hne
    have : closedPoints X = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hne y hy
    rw [this, Set.inter_empty, closure_empty] at h1
    exact (Set.univ_nonempty (α := X)).ne_empty h1.symm
  haveI : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  let g : Spec (X.residueField x) ⟶ Spec (CommRingCat.of K) := X.fromSpecResidueField x ≫ s
  refine ⟨x, (Spec.preimage g).hom, ?_, ?_⟩
  · have hg : g = Spec.map (Spec.preimage g) := (Spec.map_preimage g).symm
    haveI : LocallyOfFiniteType (Spec.map (Spec.preimage g)) := by
      rw [← hg]; infer_instance
    have hft : (Spec.preimage g).hom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
    letI := (Spec.preimage g).hom.toAlgebra
    haveI : Algebra.FiniteType K (X.residueField x) := hft
    exact (finite_of_finite_type_of_isJacobsonRing K (X.residueField x) : Module.Finite K _)
  · rw [CommRingCat.ofHom_hom]; exact (Spec.map_preimage g).symm

end KLOS.Neron.Spec.SplittingField

end
