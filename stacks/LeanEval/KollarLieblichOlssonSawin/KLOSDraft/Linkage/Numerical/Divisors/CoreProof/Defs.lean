module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk

set_option maxSynthPendingDepth 3

/-!
# Definitions for the proof of `KLOS.degreeFam_eq_of_isci`

* `commonZero M t`: the scheme-theoretic common zero locus `Z(t_1) ∩ ⋯ ∩ Z(t_d)` of sections
  `t_j` of invertible sheaves `M_j` (an ideal sheaf on `X`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}}

/-- The ideal sheaf of the scheme-theoretic common zero locus of sections `t_j` of `M_j`. -/
def commonZero {d : ℕ} (M : Fin d → X.Modules) (t : ∀ j, Γ(M j, ⊤)) : X.IdealSheafData :=
  ⨆ j, Stacks.Chow.zeroSchemeOfSection X (M j) (t j)

/-- `μ = length_{𝒪_{X,a}} 𝒪_{X,a}/(t_1, …, t_d)` (as a natural number). -/
def muLen {d : ℕ} (M : Fin d → X.Modules) (t : ∀ j, Γ(M j, ⊤)) (a : X) : ℕ :=
  (Module.length (X.presheaf.stalk a)
    (X.presheaf.stalk a ⧸ IdealSheafData.stalk (commonZero M t) a)).toNat

end KLOS.CoreProof

end
