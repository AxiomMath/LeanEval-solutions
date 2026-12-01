module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs

set_option maxSynthPendingDepth 3

/-!
# Definitions for the proof of book 6.4.10 (`liftDeg_cycleDegree`)

* `Lift6410.Phi k f L D z = Σ_{w ∈ Z ∩ D} deg_L(w)` (sum over the components of `Z ∩ D`).
* `Lift6410.mixedDeg k f N L z s = (N · L^s · Z)` for `Z = closure {z}` (junk `0` if `dim Z > s+1`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- `Σ_{w ∈ interComps D z} deg_L(w)` (as a real number). -/
def Phi (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (D : Set (CodimOne X)) (z : X) : ℝ :=
  ∑ᶠ w ∈ interComps D z, (cycleDegree k f L w : ℝ)

/-- An invertible `𝒪_X`-module, bundled. -/
structure InvMod (X : Scheme.{u}) where
  M : X.Modules
  [inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

attribute [instance] InvMod.inv

/-- `(N · L^s · Z)` for `Z = closure {z}` with its reduced structure. -/
def mixedDeg (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (N L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (z : X) (s : ℕ) : ℤ :=
  if h : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤ ((s + 1 : ℕ) : WithBot ℕ∞) then
    haveI : ∀ j : Fin (s + 1), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        ((fun j : Fin (s + 1) => if (j : ℕ) = 0 then N else L) j) := by
      intro j; dsimp only; split_ifs <;> infer_instance
    intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (s + 1) h
      (fun j : Fin (s + 1) => if (j : ℕ) = 0 then N else L)
  else 0

/-- `(L · L^s · Z) = deg_L(Z)` when `height z = s + 1`. -/
theorem mixedDeg_self [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (z : X) (s : ℕ)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) : mixedDeg k f L L z s = cycleDegree k f L z := by
  have hz' : (height z).toNat = s + 1 := by rw [hz]; rfl
  unfold mixedDeg cycleDegree
  rw [hz']
  simp only [ite_self]

end KLOS.Lift6410

end
