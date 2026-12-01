module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Pts

set_option maxSynthPendingDepth 3

/-!
# Curve form of Hilbertianity (H5, book 7.5.15, 7.5.7)

Over a Hilbertian field, the nonempty Zariski opens of the affine translate `a₀ + W` of the system
`U = W + k a₀` of lifts contain a member `a₀ + w` whose zero locus meets the curve `C` in a single
point (the hyperplane section of the curve `C ⊂ ℙ(U^∨)`, embedded for `m ≫ 0` by the sections
vanishing on `T`, is irreducible for a non-thin set of hyperplanes).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **H5** (EXTERNAL, hard; book 7.5.15 via 7.5.7 / `IsHilbertian`: the complement of a thin subset
of `k^N` meets every nonempty Zariski open).  `P` is a scale-invariant property holding for general
members of the system `U` of lifts; then it holds for a member of the translate `a₀ + W` whose zero
locus meets the curve `C` in exactly one point. -/
theorem exists_hilbert_member [IsProper f] (hk : IsHilbertian k) (h : NPVar X k f)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) (C : Set X)
    (hC : IsClosed C ∧ IsIrreducible C) (hCdim : topologicalKrullDim C = 1)
    {T : Scheme.{u}} (g : T ⟶ redSub C) [IsClosedImmersion g]
    [IsFinite (g ≫ redSubι C ≫ f)] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m),
      (∀ y : T, (g ≫ redSubι C) y ∈ Stacks.Ample.nonvanishingLocus _ (secA a₀)) →
      ∀ P : Stacks.Bertini.globalSections k f (tensorPowModule X L m) → Prop,
        IsGeneral (k := k)
          (V := (LinearMap.ker (resLin (f := f) (g ≫ redSubι C) (tensorPowModule X L m)) ⊔
            Submodule.span k {a₀} : Submodule k _)) (fun v => P v) →
        (∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) →
        ∃ w ∈ LinearMap.ker (resLin (f := f) (g ≫ redSubι C) (tensorPowModule X L m)),
          P (a₀ + w) ∧ ∃ c : X, C ∩ KLOS.Bertini.zeroLocus (tensorPowModule X L m)
            (secA (a₀ + w)) = {c} := by
  haveI := h.isLocallyNoetherian
  obtain ⟨m₁, hm₁⟩ := serre_generated h L hL (g ≫ redSubι C)
  refine ⟨max m₁ 1, fun m hm a₀ hnv P hP hsc => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  have hMamp : IsAmple X (tensorPowModule X L m) := isAmple_tensorPowModule L hL hm3
  exact HP.hilbert_core h hk (tensorPowModule X L m) hMamp C hC hCdim (g ≫ redSubι C)
    (HP.exists_mem_not_range (f := f) C hC hCdim g) (hm₁ m hm1) a₀ hnv P hP hsc

end KLOS.Link.Lift

end
