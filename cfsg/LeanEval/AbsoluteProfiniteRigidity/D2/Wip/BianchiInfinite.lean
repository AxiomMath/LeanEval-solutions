module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

@[expose] public section

namespace AbsoluteProfiniteRigidity.BianchiInfinite

universe u

/-- Upper-triangular transvections give a homomorphism from the additive group of a ring into
its degree-two projective special linear group. -/
def transvectionHom (R : Type u) [CommRing R] :
    Multiplicative R →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) R where
  toFun b := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R))
    (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) b.toAdd)
  map_one' := by
    change QuotientGroup.mk' _ (Matrix.SpecialLinearGroup.transvection _ 0) = 1
    rw [Matrix.SpecialLinearGroup.transvection_coeff_zero]
    exact map_one _
  map_mul' x y := by
    change QuotientGroup.mk' _ (Matrix.SpecialLinearGroup.transvection _ (x.toAdd + y.toAdd)) = _
    rw [Matrix.SpecialLinearGroup.transvection_add]
    exact map_mul _ _ _

theorem transvectionHom_injective (R : Type u) [CommRing R] :
    Function.Injective (transvectionHom R) := by
  intro x y hxy
  have hmem := QuotientGroup.eq_iff_div_mem.mp hxy
  rw [div_eq_mul_inv, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add] at hmem
  have hadd : x.toAdd + -y.toAdd = 0 :=
    (Matrix.SpecialLinearGroup.transvection_mem_center_iff
      (show (0 : Fin 2) ≠ 1 by decide) _).mp hmem
  have hsub : x.toAdd - y.toAdd = 0 := by
    simpa [sub_eq_add_neg] using hadd
  cases x with
  | ofAdd x =>
    cases y with
    | ofAdd y =>
      simpa using sub_eq_zero.mp hsub

theorem infinite_projectiveSpecialLinearGroup_fin_two
    (R : Type u) [CommRing R] [Infinite R] :
    Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) :=
  Infinite.of_injective (transvectionHom R) (transvectionHom_injective R)

/-- In particular, the Bianchi group appearing in the challenge is not finite. -/
theorem infinite_bianchiGroup_three : Infinite (BianchiGroup 3) := by
  let infiniteRing : Infinite (RingOfIntegers 3) :=
    Infinite.of_injective (fun n : ℕ ↦ (n : RingOfIntegers 3)) Nat.cast_injective
  exact @infinite_projectiveSpecialLinearGroup_fin_two _ _ infiniteRing

end AbsoluteProfiniteRigidity.BianchiInfinite
