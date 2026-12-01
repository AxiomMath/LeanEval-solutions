module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Finite extensions of fields finitely generated over `ℚ`
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil

/-- A finite extension of a field of characteristic `0` has characteristic `0`. -/
theorem charZero_of_finite {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] :
    CharZero L :=
  charZero_of_injective_algebraMap (algebraMap K L).injective

/-- A finite extension of a field essentially of finite type over `ℚ` is essentially of finite
type over `ℚ`. -/
theorem essFiniteType_of_finite {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] (hK : Algebra.EssFiniteType ℚ K) :
    haveI : CharZero L := charZero_of_finite (K := K)
    Algebra.EssFiniteType ℚ L := by
  haveI : CharZero L := charZero_of_finite (K := K)
  haveI : IsScalarTower ℚ K L := inferInstance
  haveI : Module.Finite K L := inferInstance
  haveI : Algebra.EssFiniteType K L := inferInstance
  haveI := hK
  exact Algebra.EssFiniteType.comp ℚ K L

end KLOS.MordellWeil

end
