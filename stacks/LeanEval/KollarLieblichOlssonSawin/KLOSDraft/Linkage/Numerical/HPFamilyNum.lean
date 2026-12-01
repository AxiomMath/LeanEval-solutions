module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamilyPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamilyAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Principal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs

set_option maxSynthPendingDepth 3

/-!
# Numerical relations between members of a pair pencil
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS

universe u

namespace KLOS.HPL

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- If `div g = n [y] - n' [y']` (`y ≠ y'`), then `n deg_L y = n' deg_L y'`. -/
theorem degree_rel [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] {y y' : CodimOne X} {n n' : ℤ}
    (hne : y ≠ y') (g : X.functionField)
    (hord : ∀ z : CodimOne X, X.ord g z.1 = (if z = y then n else 0) - (if z = y' then n' else 0)) :
    n * degree k f d L y = n' * degree k f d L y' := by
  have h0 := DegFacts.sum_ord_mul_degree_eq_zero' hX d hdX L g
  rw [finsum_eq_sum_of_support_subset (s := ({y, y'} : Finset (CodimOne X)))] at h0
  · rw [Finset.sum_pair hne, hord y, hord y'] at h0
    simp only [if_true, if_neg hne, if_neg (Ne.symm hne)] at h0
    linarith
  · intro z hz
    simp only [Function.mem_support] at hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hcon
    push Not at hcon
    apply hz
    rw [hord z, if_neg hcon.1, if_neg hcon.2]
    simp

end KLOS.HPL

end
