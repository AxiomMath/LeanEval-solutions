module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.DivisorSheaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration

set_option maxSynthPendingDepth 3

/-!
# A multiple of an ample prime `ℚ`-Cartier divisor is the class of an invertible sheaf
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The effective Weil divisor `N · [H]`. -/
def multPrime (N : ℕ) (H : CodimOne X) : WeilDivisor X :=
  N • (codimOneEquivPrimeDivisor X H).toWeilDivisor

theorem multPrime_val (N : ℕ) (H : CodimOne X) (Z : PrimeDivisor X) :
    (multPrime N H).val Z = if Z = codimOneEquivPrimeDivisor X H then (N : ℤ) else 0 := by
  by_cases h : Z = codimOneEquivPrimeDivisor X H
  · subst h
    simp [multPrime, PrimeDivisor.toWeilDivisor_val_self]
  · simp [multPrime, h, PrimeDivisor.toWeilDivisor_val_of_ne h]

theorem multPrime_val_codimOne (N : ℕ) (H : CodimOne X) (y : CodimOne X) :
    (multPrime N H).val (codimOneEquivPrimeDivisor X y) = (N • primeDiv H) y := by
  rw [multPrime_val]
  simp [primeDiv, Pi.single_apply]

theorem isCartierAtD_multPrime [CompactSpace X] (H : CodimOne X) (N : ℕ)
    (hCart : ∀ x : X, ∃ g : X.functionField, g ≠ 0 ∧
      ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord g y.1 = N * primeDiv H y) (x : X) :
    IsCartierAtD (multPrime N H) x := by
  obtain ⟨g, hg0, hg⟩ := hCart x
  refine ⟨g, hg0, fun Z hZ => ?_⟩
  let y : CodimOne X := ⟨Z.genericPoint, Z.coheight_genericPoint⟩
  have h1 := hg y (specializes_iff_mem_closure.mp hZ)
  have h2 := multPrime_val_codimOne N H y
  have hy : codimOneEquivPrimeDivisor X y = Z := by
    apply PrimeDivisor.genericPoint_injective
    simp [y]
  rw [hy] at h2
  rw [h2]
  simpa [y] using h1

theorem exists_invertible_multPrime [CompactSpace X] (H : CodimOne X) (N : ℕ)
    (hCart : ∀ x : X, ∃ g : X.functionField, g ≠ 0 ∧
      ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord g y.1 = N * primeDiv H y) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      HasDivClass L (N • primeDiv H) := by
  have hD : ∀ Z, 0 ≤ (multPrime N H).val Z := fun Z => by
    rw [multPrime_val]; split_ifs <;> simp
  have hC := isCartierAtD_multPrime H N hCart
  haveI := divisorIdeal_isEffectiveCartier _ hD hC
  have hinv : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal (multPrime N H))) :=
    Stacks.Divisors.isTensorInvertible_invertibleSheaf _
  have hinv' : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal (multPrime N H))) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hinv
  refine ⟨_, hinv', ?_⟩
  refine ⟨multPrime N H, fun y => multPrime_val_codimOne N H y, ?_⟩
  exact divisorIdeal_class _ hD hC

end KLOS

end
