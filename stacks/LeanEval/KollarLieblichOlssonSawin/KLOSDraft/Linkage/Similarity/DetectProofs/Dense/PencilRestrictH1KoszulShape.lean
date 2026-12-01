module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulShapeAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaves E1, E2: the exterior powers of `⨁_j (A^{m'_j})^∨`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

/-- **Leaf E1 (shape).**  `⋀^p (⨁_j (A^{m'_j})^∨) ⊗ A^m ≅ ⨁_{|J| = p} A^{m - m'_J}` for `m ≥ Σ m'_j`
(the exterior power of a direct sum of invertible sheaves is the sum of the tensor products of
the summands over `p`-element subsets, and `(A^{-a}) ⊗ A^m = A^{m - a}`). -/
theorem kE_shape (p : ℕ) (hp1 : 1 ≤ p) (hpc : p ≤ c) (m : ℕ) (hm : ∑ j, m' j ≤ m) :
    Nonempty (twT X A (exteriorPower (kE A m') (p : ℤ)) m ≅
      ⨁ fun J : {J : Finset (Fin c) // J.card = p} =>
        twT X A (SheafOfModules.unit X.ringCatSheaf) (m - ∑ j ∈ J.1, m' j)) :=
  ShapeAux.shape_all A (Fin c) m' p m hm

/-- **Leaf E2 (rank).**  The `(c+1)`-st exterior power of a rank-`c` locally free sheaf vanishes. -/
theorem kE_extPower_succ_isZero : IsZero (exteriorPower (kE A m') ((c + 1 : ℕ) : ℤ)) :=
  ShapeAux.isZero_extPower_kE' A m' (c + 1) (by simp)

end KLOS.Lsim.Dense

end
