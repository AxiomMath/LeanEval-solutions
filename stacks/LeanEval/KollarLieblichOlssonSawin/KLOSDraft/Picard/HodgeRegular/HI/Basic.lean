module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Intersect2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Invertible
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree

set_option maxSynthPendingDepth 3

/-!
# Hodge index for regular surfaces: basic notation (cluster `HI`)

`hh g F i = dim_k Hⁱ(Y, F)`, and the integer twists `D^{⊗n}`, `ω ⊗ D^{⊗n}` used in the proof of
Hartshorne V.1.9.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- `hⁱ(F) = dim_k Hⁱ(Y, F)`. -/
def hh (g : Y ⟶ Spec (.of k)) (F : Y.Modules) (i : ℕ) : ℕ :=
  Module.finrank k (cohomologyOverField k g F i)

/-- `D^{⊗ n}`. -/
def tw (D : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    Y.Modules :=
  twistedSheaf (SheafOfModules.unit Y.ringCatSheaf) (fun _ : Fin 1 => D) (fun _ => n)

/-- `D₁^{⊗ a} ⊗ D₂^{⊗ b}`. -/
def tw2 (D₁ D₂ : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₁]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₂] (a b : ℤ) : Y.Modules :=
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![D₁, D₂] j) :=
    fun j => by fin_cases j <;> assumption
  twistedSheaf (SheafOfModules.unit Y.ringCatSheaf) ![D₁, D₂] ![a, b]

/-- Euler characteristic `χ(F) = h⁰ - h¹ + h²` (surfaces). -/
def chi (g : Y ⟶ Spec (.of k)) (F : Y.Modules) : ℤ :=
  ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * (hh g F i : ℤ)

instance isInvertible_tw (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (tw D n) :=
  isInvertible_twistedSheaf_unit _ _

instance isInvertible_tw2 (D₁ D₂ : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₁]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₂] (a b : ℤ) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (tw2 D₁ D₂ a b) :=
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (![D₁, D₂] j) :=
    fun j => by fin_cases j <;> assumption
  isInvertible_twistedSheaf_unit _ _

end KLOS.HI

end
