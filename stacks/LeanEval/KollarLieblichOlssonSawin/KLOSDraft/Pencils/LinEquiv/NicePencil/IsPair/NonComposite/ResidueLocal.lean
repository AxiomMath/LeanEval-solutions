module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ResidueSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# Local-ring bookkeeping for `residue_const_of_geomIntegral`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem ord_pos_iff_mem_maximalIdeal {y : X} (hy : coheight y = 1) {a : X.presheaf.stalk y}
    (ha : a ≠ 0) :
    0 < X.ord (algebraMap (X.presheaf.stalk y) X.functionField a) y ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
  have hw : algebraMap (X.presheaf.stalk y) X.functionField a ≠ 0 :=
    fun h => ha ((IsFractionRing.injective (X.presheaf.stalk y) X.functionField)
      (by simpa using h))
  rw [← Scheme.valuationAt_algebraMap_lt_one_iff hy a]
  set w := algebraMap (X.presheaf.stalk y) X.functionField a
  have h1 : ¬ (0 < X.ord w y) ↔ ¬ (Scheme.valuationAt y hy w < 1) := by
    rw [not_lt, not_lt]
    have e1 : X.ord w y ≤ 0 ↔ 0 ≤ X.ord w⁻¹ y := by
      rw [KLOS.ord_inv hw y]; omega
    rw [e1, ← Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero hw),
      ← Scheme.valuationAt_le_one_iff hy, map_inv₀]
    have hv : Scheme.valuationAt y hy w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw
    exact (inv_le_one₀ (zero_lt_iff.mpr hv))
  exact not_iff_not.1 h1

variable {k : Type u} [Field k]

/-- The `k`-algebra structure on the stalk of a `k`-scheme. -/
@[instance_reducible]
def stalkAlg (f : X ⟶ Spec (.of k)) (y : X) : Algebra k (X.presheaf.stalk y) :=
  ((X.presheaf.germ ⊤ y trivial).hom.comp (f.appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra

theorem stalk_compat_fn (f : X ⟶ Spec (.of k)) (y : X) (c : k) :
    @algebraMap k X.functionField _ _ (functionFieldAlgebra f) c =
      algebraMap (X.presheaf.stalk y) X.functionField
        (@algebraMap k _ _ _ (stalkAlg f y) c) := by
  have := Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) (x := y) trivial
    (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  simp only [functionFieldAlgebra, stalkAlg, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  symm; apply TopCat.Presheaf.germ_stalkSpecializes_apply

theorem stalk_compat_res (f : X ⟶ Spec (.of k)) (y : X) (c : k) :
    (X.residue y).hom (@algebraMap k _ _ _ (stalkAlg f y) c) =
      @algebraMap k _ _ _ (FreshPair.resAlg f y) c := rfl

end KLOS.NicePencil.IsPairProof

end
