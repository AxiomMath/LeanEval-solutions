module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1

set_option maxSynthPendingDepth 3

/-!
# Bertini for `(R₁)` (regularity in codimension one)

Node `bertini_R1_ci`: if `Z` is regular in codimension `1`, so is a general complete intersection.
Proof plan: apply `bertini_smooth_ci` to the (open) regular locus `Z_reg ⊆ Z` (char 0: smooth = regular),
and a dimension count (general members cut the singular locus, of codimension `≥ 2` in `Z`, in
codimension `≥ 2` in `Z ∩ Z(s)`).  Not yet proved.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f]

theorem bertini_R1_ci {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : IsR1 Z.subscheme) :
    IsGeneral (k := k) (V := ∀ i, V i)
      (fun s => IsR1 (cut Z L (fun i => sec (s i))).subscheme) :=
  bertini_prop_ci f SmoothCI.localSchemeProp_isR1 SmoothCI.smoothAscent_isR1
    SmoothCI.genericFibre_isR1 L V hV Z hZ

end KLOS.Bertini

end
