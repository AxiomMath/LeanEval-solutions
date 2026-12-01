module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Twisted
public import CFSG.LieType.Chevalley.GraphFixedRootBruhat

/-!
# Node family `lf-TwE`: `²E6(q)` and `³D4(q)` over large fields

Model group `C = graphFixedRootGroup t K σ` (`≃* DerivedCentralQuotient (twistedFixedGroup ..)`,
the catalogue carrier).  Relative simple root groups `fixedOrbitX a c`, `fixedOrbitY a c`,
`c ∈ orbitField a` (the field `F_a`).  Standard automorphisms (`AutForm.Twisted`):
`compatDiagAutHom u * fieldActor σ δ` (²E6), `fieldActor σ δ` (³D4); they act by
`X_a(c) ↦ X_a(u a · δ|F_a c)`, `Y_a(c) ↦ Y_a((u a)⁻¹ δ|F_a c)` — no permutation of the relative
roots, so no pairing is needed.  Same route as `E/`: bounded product of conjugates of relative simple
root groups (Bruhat: `fixed_root_Bruhat_decomposition`), one–parameter torus `fixedOrbitH a u`
(acts by `u^{±2}`, `orbitRankOneHomFixed : SL2 (F_a) →* C`), `sur_a` over `F_a`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E

variable (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K)

/-- The model group. -/
abbrev TwC := graphFixedRootGroup t K σ.toRingHom

/-- Relative simple root field `F_a`. -/
abbrev TwF (a : Fin t.foldedTag.rank) := orbitField t K σ.toRingHom a

/-- `X_a(c)` (`sg = false`) / `Y_a(c)` (`sg = true`). -/
@[expose] def twRoot (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) : TwC t K σ :=
  if sg then fixedOrbitY t K σ.toRingHom a c else fixedOrbitX t K σ.toRingHom a c

/-- Pattern product of conjugated relative simple root elements. -/
@[expose] def twPat {n : ℕ} (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool)
    (g : Fin n → TwC t K σ) (c : (j : Fin n) → TwF t K σ (a j)) : TwC t K σ :=
  prodFin fun j => g j * twRoot t K σ (sg j) (a j) (c j) * (g j)⁻¹

/-- Standard class: diagonal (compatible with the twist) · field. -/
@[expose] def twStd : Set (MulAut (TwC t K σ)) :=
  {γ | ∃ (u : (a : Fin t.foldedTag.rank) → (TwF t K σ a)ˣ) (δ : K ≃+* K),
    γ = compatDiagAutHom t K σ.toRingHom u * fieldActor σ δ}

end NikolovSegal.Quasisimple.LargeField.TwE
