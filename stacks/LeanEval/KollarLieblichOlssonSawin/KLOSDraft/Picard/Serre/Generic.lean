module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.FiniteDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Vanish
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.SpanRestrictInvertible
public import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Generic facts about sections of `L^m`

* a nonzero section of an invertible module on an integral scheme does not vanish at the generic point;
* `L^m` is coherent and `Γ(X, L^m)` is finite dimensional over `k` when `X` is proper over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem genericPoint_mem_nv [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] {t : Γ(L, ⊤)} (ht : t ≠ 0) :
    genericPoint X ∈ Stacks.Ample.nonvanishingLocus L t := by
  have h0 := Stacks.AlgebraicGeometry.ReflexiveModules.Γgerm_genericPoint_ne_zero_of_ne_zero L ht
  rw [Stacks.Ample.mem_nonvanishingLocus_iff]
  intro hmem
  apply h0
  have hF : IsLocalRing.maximalIdeal (X.presheaf.stalk (genericPoint X)) = ⊥ := by
    letI : Field (X.presheaf.stalk (genericPoint X)) := (inferInstance : Field X.functionField)
    exact IsLocalRing.maximalIdeal_eq_bot
  have : Stacks.ModuleStalk.maximalSmul L (genericPoint X) = ⊥ := by
    unfold Stacks.ModuleStalk.maximalSmul
    rw [hF]; simp
  rw [this] at hmem
  simpa using hmem

/-- A nonzero section does not have the full zero set. -/
theorem zeroSetOf_ne_univ_of_ne_zero [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] {t : Γ(L, ⊤)} (ht : t ≠ 0) :
    zeroSetOf L t ≠ Set.univ := by
  intro h
  have : genericPoint X ∈ zeroSetOf L t := by rw [h]; trivial
  exact this (genericPoint_mem_nv L ht)

/-- The finite dimensionality of the sections of an invertible module on a proper `k`-scheme. -/
theorem finiteDimensional_globalSections_invertible (f : X ⟶ Spec (.of k)) [IsProper f]
    (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    FiniteDimensional k (Stacks.Bertini.globalSections k f M) :=
  haveI : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f M 1
  finiteDimensional_globalSections f M

end KLOS.Serre

end
