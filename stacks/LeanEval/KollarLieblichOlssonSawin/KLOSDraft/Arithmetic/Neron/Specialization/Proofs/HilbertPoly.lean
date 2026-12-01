module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Gauss
public import Mathlib.FieldTheory.RatFunc.IntermediateField

set_option maxSynthPendingDepth 3

/-!
# From a separable algebraic element over `k(X)` to infinitely many irreducible specializations
(helper for node HG)
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Neron.Spec.Proofs

theorem exists_hilbert_poly {k : Type*} [Field k] (hH : KLOS.IsHilbertian k)
    {L : Type*} [Field L] [Algebra (RatFunc k) L] (θ : L)
    (hint : IsIntegral (RatFunc k) θ) (hsep : (minpoly (RatFunc k) θ).Separable) :
    ∃ P : (Polynomial k)[X], {a : k | Irreducible (P.map (Polynomial.evalRingHom a))}.Infinite ∧
      Polynomial.aeval θ (P.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
  set m := minpoly (RatFunc k) θ with hm
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  obtain ⟨P, hprim, u, hu, hPm⟩ :=
    KLOS.exists_primitive_scalar_multiple (R := Polynomial k) (F := RatFunc k) m hm0
  have hmirr : Irreducible m := minpoly.irreducible hint
  have hirrmap : Irreducible (P.map (algebraMap (Polynomial k) (RatFunc k))) := by
    rw [hPm]
    exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit hu))).mpr hmirr
  have hPirr : Irreducible P :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mpr hirrmap
  have hdeg : P.natDegree = m.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k)
      (RatFunc k)) P, hPm, Polynomial.natDegree_C_mul hu]
  have hpos : 0 < P.natDegree := hdeg ▸ minpoly.natDegree_pos hint
  have hsepP : (P.map (algebraMap (Polynomial k) (RatFunc k))).Separable := by
    rw [hPm]
    have hunit : IsUnit (C u) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
    unfold Polynomial.Separable at hsep ⊢
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    exact (isCoprime_mul_unit_left_left hunit _ _).mpr
      ((isCoprime_mul_unit_left_right hunit _ _).mpr hsep)
  refine ⟨P, hH P hPirr hpos hsepP, ?_⟩
  have : Polynomial.aeval θ (C u * m) = 0 := by simp [hm, minpoly.aeval]
  rw [← hPm] at this
  exact this

end KLOS.Neron.Spec.Proofs

end
