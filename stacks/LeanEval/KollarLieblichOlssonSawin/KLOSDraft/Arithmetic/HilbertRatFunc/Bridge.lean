module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `isHilbertian_ratFunc_of_isHilbertian`

`β : K[T][t] → K(t)[T]` (swap the variables, then map `K[t] → K(t)`), clearing denominators,
and irreducibility of `scaleRoots` over a field.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc.Bridge

/-- Over a field, scaling roots by a nonzero scalar preserves irreducibility (one direction). -/
theorem irreducible_scaleRoots_of_irreducible {E : Type*} [Field E] {p : E[X]} {s : E}
    (hs : s ≠ 0) (hp : Irreducible p) : Irreducible (p.scaleRoots s) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hback : ∀ q : E[X], (q.scaleRoots s).scaleRoots s⁻¹ = q := fun q => by
    rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one]
  refine ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at hu
    exact isUnit_iff_degree_eq_zero.mpr hu
  · have hne : a * b ≠ 0 := hab ▸ scaleRoots_ne_zero hp0 s
    have ha : a ≠ 0 := left_ne_zero_of_mul hne
    have hb : b ≠ 0 := right_ne_zero_of_mul hne
    have hpe : p = a.scaleRoots s⁻¹ * b.scaleRoots s⁻¹ := by
      rw [← mul_scaleRoots' _ _ _ (by simp [ha, hb]), ← hab, hback]
    rcases hp.isUnit_or_isUnit hpe with h | h
    · left
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h
      exact isUnit_iff_degree_eq_zero.mpr h
    · right
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h
      exact isUnit_iff_degree_eq_zero.mpr h

theorem irreducible_scaleRoots_iff {E : Type*} [Field E] {p : E[X]} {s : E}
    (hs : s ≠ 0) : Irreducible (p.scaleRoots s) ↔ Irreducible p := by
  refine ⟨fun h => ?_, irreducible_scaleRoots_of_irreducible hs⟩
  have := irreducible_scaleRoots_of_irreducible (inv_ne_zero hs) h
  rwa [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one] at this

/-- Irreducibility of the integral normalization after mapping into a field. -/
theorem irreducible_map_integralNormalization_iff {R E : Type*} [CommRing R] [Field E]
    (p : R[X]) (ψ : R →+* E) (h : ψ p.leadingCoeff ≠ 0) :
    Irreducible (p.integralNormalization.map ψ) ↔ Irreducible (p.map ψ) := by
  have hrel : p.integralNormalization.map ψ * C (ψ p.leadingCoeff) =
      (p.map ψ).scaleRoots (ψ p.leadingCoeff) := by
    rw [← map_scaleRoots _ _ _ h, ← integralNormalization_mul_C_leadingCoeff, Polynomial.map_mul,
      map_C]
  rw [← irreducible_mul_isUnit (isUnit_C.mpr (IsUnit.mk0 _ h)), hrel,
    irreducible_scaleRoots_iff h]

variable (K : Type*) [Field K]

/-- `β : K[T][t] → K(t)[T]`, `T ↦ T`, `t ↦ t ∈ K(t)`. -/
def beta : (Polynomial (Polynomial K)) →+* Polynomial (RatFunc K) :=
  (mapRingHom (algebraMap (Polynomial K) (RatFunc K))).comp
    (Bivariate.swap (R := K)).toRingEquiv.toRingHom

theorem beta_injective : Function.Injective (beta K) := by
  intro x y h
  have := Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K)) h
  exact (Bivariate.swap (R := K)).injective this

theorem beta_swap (p : Polynomial (Polynomial K)) :
    beta K (Bivariate.swap p) = p.map (algebraMap (Polynomial K) (RatFunc K)) := by
  have h := (Bivariate.swap (R := K)).symm_apply_apply p
  rw [Bivariate.swap_symm] at h
  simp [beta, h]

theorem beta_C_C (x : K) : beta K (C (C x)) = C (algebraMap K (RatFunc K) x) := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_C_C]
  simp

theorem beta_C_X : beta K (C X) = X := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_X]
  simp

theorem beta_X : beta K X = C RatFunc.X := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_Y]
  simp

/-- The key square: `ev_{c} ∘ β = (K[t] → K(t)) ∘ (T ↦ c)`. -/
theorem evalRingHom_comp_beta (c : K) :
    (evalRingHom (algebraMap K (RatFunc K) c)).comp (beta K) =
      (algebraMap (Polynomial K) (RatFunc K)).comp (mapRingHom (evalRingHom c)) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext x
    simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_C_C]
    simp
  · simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_X]
    simp
  · simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_Y]
    simp

/-- Clearing denominators. -/
theorem exists_clear (f : (Polynomial (RatFunc K))[X]) :
    ∃ q : Polynomial K, q ≠ 0 ∧ ∃ f1 : (Polynomial (Polynomial K))[X],
      f1.map (beta K) = C (C (algebraMap (Polynomial K) (RatFunc K) q)) * f := by
  letI : Algebra (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) := Polynomial.algebra _ _
  have halg : algebraMap (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) =
      mapRingHom (algebraMap (Polynomial K) (RatFunc K)) := by
    ext : 1 <;> simp [Polynomial.algebra]
  haveI : IsLocalization ((nonZeroDivisors (Polynomial K)).map (C : Polynomial K →+* _))
      (Polynomial (RatFunc K)) := Polynomial.isLocalization _ _
  obtain ⟨b, hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ((nonZeroDivisors (Polynomial K)).map C) f
  obtain ⟨q, hq, rfl⟩ := Submonoid.mem_map.mp hb
  refine ⟨q, nonZeroDivisors.ne_zero hq,
    (IsLocalization.integerNormalization ((nonZeroDivisors (Polynomial K)).map C) f).map
      (Bivariate.swap (R := K)).toRingEquiv.toRingHom, ?_⟩
  have hcomp : (beta K).comp (Bivariate.swap (R := K)).toRingEquiv.toRingHom =
      algebraMap (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) := by
    rw [halg]; exact RingHom.ext fun p => beta_swap K p
  rw [Polynomial.map_map, hcomp, hspec, Algebra.smul_def]
  simp [halg]

theorem finite_eval_eq_zero {a : Polynomial (Polynomial K)} (ha : a ≠ 0) :
    {c : K | mapRingHom (evalRingHom c) a = 0}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, a.coeff n ≠ 0 := by
    by_contra h; push Not at h; exact ha (Polynomial.ext h)
  refine (finite_setOf_isRoot hn).subset fun c hc => ?_
  have := congrArg (fun p => p.coeff n) hc
  simpa [coeff_map] using this

end KLOS.HilbertRatFunc.Bridge

end
