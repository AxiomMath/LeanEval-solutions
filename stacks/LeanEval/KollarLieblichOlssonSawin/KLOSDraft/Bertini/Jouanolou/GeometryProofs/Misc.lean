module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs

set_option maxSynthPendingDepth 3

/-!
# Miscellaneous facts on zero loci of sections

Zero loci versus nonvanishing loci, invariance of `Z(σ)` under multiplication by a unit or a
nonzero scalar, and Noetherianity of proper schemes over a field.

## Main results
* `KLOS.Bertini.Jouanolou.Misc.mem_zeroLocus_iff'` : `x ∈ Z(s) ↔ x ∉ nonvanishingLocus s`.
* `KLOS.Bertini.Jouanolou.Misc.zeroLocus_smul_of_isUnit`, `locus_smul` : `Z(a • s) = Z(s)` for a
  unit (resp. nonzero scalar) `a`.
* `KLOS.Bertini.Jouanolou.Misc.noetherianSpace_of_isProper` : a proper `k`-scheme is a Noetherian
  space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.Misc

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem mem_zeroLocus_iff' (s : Γ(L, ⊤)) (x : X) :
    x ∈ zeroLocus L s ↔ x ∉ nonvanishingLocus L s :=
  Ratio.mem_zeroLocus_iff s x

theorem zeroLocus_smul_of_isUnit (a : Γ(X, ⊤)) (ha : IsUnit a) (s : Γ(L, ⊤)) :
    zeroLocus L (a • s) = zeroLocus L s := by
  ext x
  rw [mem_zeroLocus_iff', mem_zeroLocus_iff', nonvanishingLocus_smul, X.basicOpen_of_isUnit ha]
  simp

theorem locus_smul (V : LinSys f L) (σ : V) {c : k} (hc : c ≠ 0) : locus (c • σ) = locus σ := by
  have hu : IsUnit (Stacks.Bertini.baseRingHom k f c) := (isUnit_iff_ne_zero.mpr hc).map _
  exact zeroLocus_smul_of_isUnit _ hu _

theorem noetherianSpace_of_isProper [IsProper f] : TopologicalSpace.NoetherianSpace X := by
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  infer_instance

end KLOS.Bertini.Jouanolou.Misc
end
