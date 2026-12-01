module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# Sections of line bundles on the reduced subschemes `Z`, `W` and on `Z ∩ W` (book 8.3.9, 8.7.2)

We need the sets `R^Z_{Z∩W}(H, L)` of the book (8.3.9): restrictions to `Z ∩ W` of sections of
`L^m|_Z` whose zero set is exactly `Z ∩ H`.  Sections of `L^m` along a morphism `ι : T ⟶ X`
(typically a closed immersion) are the global sections of `ι^* (L^⊗m)`; zero sets are computed with
`Stacks.Ample.nonvanishingLocus`.

NOTE for cluster L-sim (8.3.x): these are *local* definitions of this cluster; B-lead should
reconcile with whatever L-sim uses for zero sets / restriction.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {X S T : Scheme.{u}}

/-- Sections of `L^m` along `ι : T ⟶ X`: `Γ(T, ι^*(L^⊗m))`. -/
abbrev SecAlong (ι : T ⟶ X) (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) : Type u :=
  Γ((Scheme.Modules.pullback ι).obj (tensorPowModule X L m), ⊤)

/-- The zero set (in `X`) of a section of `L^m` along `ι`. -/
def zeroAlong (ι : T ⟶ X) (L : X.Modules) [IsInvertibleModule X L] (m : ℕ)
    (s : SecAlong ι L m) : Set X :=
  ι '' (Stacks.Ample.nonvanishingLocus _ s)ᶜ

/-- Restriction of sections along `g : T ⟶ S` over `ιS : S ⟶ X`. -/
def resAlong (ιS : S ⟶ X) (g : T ⟶ S) (L : X.Modules) [IsInvertibleModule X L] (m : ℕ)
    (s : SecAlong ιS L m) : SecAlong (g ≫ ιS) L m :=
  (((Scheme.Modules.pullbackComp g ιS).hom.app (tensorPowModule X L m)).val.app (op ⊤))
    ((pullbackGlobalSections g _) s)

/-- The closed immersion `Z ∩ W ⟶ X`. -/
def ιT (Z W : Set X) : interSch Z W ⟶ X := Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z

theorem snd_comp_eq (Z W : Set X) :
    Limits.pullback.snd (redSubι Z) (redSubι W) ≫ redSubι W = ιT Z W :=
  (Limits.pullback.condition).symm

variable (L : X.Modules) [IsInvertibleModule X L]

/-- Restriction `Γ(Z, L^m) → Γ(Z ∩ W, L^m)`. -/
def resZ (m : ℕ) (Z W : Set X) : SecAlong (redSubι Z) L m → SecAlong (ιT Z W) L m :=
  resAlong (redSubι Z) (Limits.pullback.fst (redSubι Z) (redSubι W)) L m

/-- Restriction `Γ(W, L^m) → Γ(Z ∩ W, L^m)`. -/
def resW (m : ℕ) (Z W : Set X) : SecAlong (redSubι W) L m → SecAlong (ιT Z W) L m :=
  fun s => (congrArg (fun ι => SecAlong ι L m) (snd_comp_eq Z W)).mp
    (resAlong (redSubι W) (Limits.pullback.snd (redSubι Z) (redSubι W)) L m s)

/-- `R^Z_{Z∩W}(H, L)` (book 8.3.9): the restrictions to `Z ∩ W` of the sections of `L^m|_Z`
(`m > 0`) whose zero set is exactly `Z ∩ H`; a subset of `⨿_m Γ(Z∩W, L^m)`. -/
def RZ (Z W : Set X) (H : CodimOne X) : Set (Σ m : ℕ, SecAlong (ιT Z W) L m) :=
  {σ | 0 < σ.1 ∧ ∃ s : SecAlong (redSubι Z) L σ.1,
    zeroAlong (redSubι Z) L σ.1 s = PD H ∩ Z ∧ resZ L σ.1 Z W s = σ.2}

/-- `R^W_{Z∩W}(H, L)`. -/
def RW (Z W : Set X) (H : CodimOne X) : Set (Σ m : ℕ, SecAlong (ιT Z W) L m) :=
  {σ | 0 < σ.1 ∧ ∃ s : SecAlong (redSubι W) L σ.1,
    zeroAlong (redSubι W) L σ.1 s = PD H ∩ W ∧ resW L σ.1 Z W s = σ.2}

/-- `H ∈ |ℚL|_irr`: `H` is a prime divisor which is the zero set of a section of some positive
power of `L` (on a normal variety this means `c·H ∼ L^m`). -/
def InQL (H : CodimOne X) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∃ s : Γ(tensorPowModule X L a, ⊤),
    (Stacks.Ample.nonvanishingLocus _ s)ᶜ = PD H

end Link

end KLOS

end
