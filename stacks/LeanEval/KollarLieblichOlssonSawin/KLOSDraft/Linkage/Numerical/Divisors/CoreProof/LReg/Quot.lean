module

public import StacksFrontier.RingTheory.Sequence.QuotientByMinimalGenerator

set_option maxSynthPendingDepth 3

/-!
# A regular sequence modulo its last element

If `τ ++ [g]` is a regular sequence in a Noetherian local ring `R` and `φ : R → T` is a
surjection with kernel `(g)`, the image of `τ` is a regular sequence in `T`.
-/

@[expose] public noncomputable section

open RingTheory.Sequence
open scoped Pointwise

namespace KLOS.CoreProof

theorem isRegular_map_of_isRegular_append {R T : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing T] (τ : List R) (g : R) (hreg : IsRegular R (τ ++ [g]))
    (φ : R →+* T) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {g}) :
    IsRegular T (τ.map φ) := by
  have hreg₃ : IsRegular R (g :: τ) :=
    IsLocalRing.isRegular_of_perm hreg (List.perm_append_comm (l₂ := [g]))
  rw [isRegular_cons_iff] at hreg₃
  letI : Algebra R T := φ.toAlgebra
  have hker' : RingHom.ker (algebraMap R T) = Ideal.span {g} := hker
  have hk : g • (⊤ : Submodule R R) = LinearMap.ker (Algebra.linearMap R T) := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker, Algebra.linearMap_apply,
      ← RingHom.mem_ker, hker', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, Submodule.mem_top, by rw [smul_eq_mul, mul_comm]⟩
  let e : QuotSMulTop g R ≃ₗ[R] T :=
    (Submodule.quotEquivOfEq _ _ hk).trans ((Algebra.linearMap R T).quotKerEquivOfSurjective hφ)
  exact (isRegular_map_algebraMap_iff_self (T := T) _).mpr ((e.isRegular_congr _).mp hreg₃.2)

end KLOS.CoreProof

end
