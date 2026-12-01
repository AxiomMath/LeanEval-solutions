module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ZeroSchemeEq
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic

set_option maxSynthPendingDepth 3

/-!
# Layer A: basic notions on sections of line bundles

Basic API for Layer A of the similarity chain: tensor powers of an invertible module are
invertible, local divisibility `LocDvd` of one global section by another near a point, and
compatibility of pulled-back sections with scalar multiplication.

## Main results
* `KLOS.Lsim.isInvertible_tpow` : tensor powers of an invertible module are invertible.
* `KLOS.Lsim.LocDvd` : `s₁` divides `s₂` near `b`.
* `KLOS.Lsim.resSec_smul` : `resSec f N (a • s) = f^♯ a • resSec f N s`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

instance isInvertible_tpow (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (m : ℕ) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (tpow Y L m) := by
  unfold tpow
  exact Scheme.Modules.isInvertible_tensorPower Y L ↑m

/-- `s₁` divides `s₂` near `b`: `s₂ = c • s₁` on an open neighbourhood of `b`. -/
def LocDvd (M : Y.Modules) (s₁ s₂ : Γ(M, ⊤)) (b : Y) : Prop :=
  ∃ V : Y.Opens, b ∈ V ∧ ∃ c : Γ(Y, V),
    c • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₁ = M.presheaf.map (homOfLE le_top).op s₂

theorem resSec_smul {W X : Scheme.{u}} (f : W ⟶ X) (N : X.Modules) (a : Γ(X, ⊤)) (s : Γ(N, ⊤)) :
    resSec f N (a • s) = f.appTop.hom a • resSec f N s :=
  Stacks.RingedSpace.pullbackUnit_smul f.toLRSHom.toShHom N (op ⊤) a s

end KLOS.Lsim

end
