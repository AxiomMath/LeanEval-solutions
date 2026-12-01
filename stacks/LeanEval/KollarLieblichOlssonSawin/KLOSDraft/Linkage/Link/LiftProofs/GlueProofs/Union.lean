module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Trace

set_option maxSynthPendingDepth 3

/-!
# The scheme-theoretic union `Z ∪ W` of two reduced closed subschemes (H4 helper)

`unionSub Z W` is the closed subscheme of `X` with ideal sheaf `I_Z ⊓ I_W`; `Z` and `W` map into it
by closed immersions `unionJZ`, `unionJW` compatible with the inclusions into `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {X : Scheme.{u}}

/-- The ideal sheaf `I_Z ∩ I_W` of the scheme-theoretic union. -/
def unionIdeal (Z W : Set X) : X.IdealSheafData := redIdeal Z ⊓ redIdeal W

/-- The scheme-theoretic union `Z ∪ W`. -/
def unionSub (Z W : Set X) : Scheme.{u} := (unionIdeal Z W).subscheme

/-- The closed immersion `Z ∪ W ⟶ X`. -/
def unionι (Z W : Set X) : unionSub Z W ⟶ X := (unionIdeal Z W).subschemeι

instance (Z W : Set X) : IsClosedImmersion (unionι Z W) :=
  inferInstanceAs (IsClosedImmersion (unionIdeal Z W).subschemeι)

/-- `Z ⟶ Z ∪ W`. -/
def unionJZ (Z W : Set X) : redSub Z ⟶ unionSub Z W :=
  Scheme.IdealSheafData.inclusion (inf_le_left : unionIdeal Z W ≤ redIdeal Z)

/-- `W ⟶ Z ∪ W`. -/
def unionJW (Z W : Set X) : redSub W ⟶ unionSub Z W :=
  Scheme.IdealSheafData.inclusion (inf_le_right : unionIdeal Z W ≤ redIdeal W)

theorem unionJZ_ι (Z W : Set X) : unionJZ Z W ≫ unionι Z W = redSubι Z :=
  Scheme.IdealSheafData.inclusion_subschemeι _

theorem unionJW_ι (Z W : Set X) : unionJW Z W ≫ unionι Z W = redSubι W :=
  Scheme.IdealSheafData.inclusion_subschemeι _

/-- Restriction of a section on `Z ∪ W` to `Z`. -/
def resUZ (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (Z W : Set X)
    (s : SecAlong (unionι Z W) L m) : SecAlong (redSubι Z) L m :=
  (congrArg (fun ι => SecAlong ι L m) (unionJZ_ι Z W)).mp (resAlong (unionι Z W) (unionJZ Z W) L m s)

/-- Restriction of a section on `Z ∪ W` to `W`. -/
def resUW (L : X.Modules) [IsInvertibleModule X L] (m : ℕ) (Z W : Set X)
    (s : SecAlong (unionι Z W) L m) : SecAlong (redSubι W) L m :=
  (congrArg (fun ι => SecAlong ι L m) (unionJW_ι Z W)).mp (resAlong (unionι Z W) (unionJW Z W) L m s)

end KLOS.Link.Lift

end
