module

public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Artinian.Ring
public import StacksFrontier.AlgebraicGeometry.Chow.CalculationMultiplicities.Multiplication

set_option maxSynthPendingDepth 3

/-!
# Support dimension helpers for `R ⧸ I`
-/

@[expose] public noncomputable section

namespace KLOS.CoreProof

theorem support_quotient_ideal {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    Module.support R (R ⧸ I) = PrimeSpectrum.zeroLocus (I : Set R) := by
  rw [Module.support_eq_zeroLocus]
  congr 2
  exact Ideal.annihilator_quotient

theorem supportDim_quotient_le_zero_of_length_ne_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (h : Module.length R (R ⧸ I) ≠ ⊤) :
    Module.supportDim R (R ⧸ I) ≤ 0 := by
  rw [Module.supportDim_quotient_eq_ringKrullDim]
  have hf : IsFiniteLength R (R ⧸ I) := Module.length_ne_top_iff.mp h
  have : IsArtinian R (R ⧸ I) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).2
  have : IsArtinianRing (R ⧸ I) := isArtinian_of_tower R this
  have : Ring.KrullDimLE 0 (R ⧸ I) := Ring.KrullDimLE.mk₀ fun _ hp => IsArtinianRing.isMaximal_of_isPrime _
  have := (Ring.krullDimLE_iff (R := R ⧸ I) (n := 0)).mp this
  simpa using this

end KLOS.CoreProof
end
