module

public import Mathlib

/-!
# Quadratic forms of the shape `Tr_{F/K} ∘ Q_F`

Let `F/K` be a finite extension of finite fields, `W` an `F`-space (hence `K`-space) and `Q` a
`K`-quadratic form on `W` whose polar form is `F`-self-adjoint and nondegenerate.  Then
`Q = Tr_{F/K} ∘ Q_F` for an `F`-quadratic form `Q_F` with nondegenerate polar form.

Used for the tag-`1` pieces of `Orbit2a/QuadPieces.lean` (`BLUEPRINT-MSForms.md` §3, O2a, quadratic
kind).  The proof uses nondegeneracy of the trace form on a finite field extension
(Lidl–Niederreiter, *Finite Fields*, Ch. 2) to represent `K`-linear functionals as `c ↦ Tr (c s)`.

## Main results

* `exists_trace_repr` : every `K`-linear functional `F → K` is `c ↦ Tr (c * s)`; `eq_of_trace_eq`,
  `trace_nondeg_aux` : `s` is unique.
* `trace_sq_char_two`, `trace_sq_nondeg`, `eq_of_trace_sq_eq` : the same with `c²` (characteristic `2`
  Frobenius).
* `exists_hform` : the `F`-valued form `h` with `Tr (c h(x, y)) = b (c x) y`.
* `exists_traceRepr_quad`, `exists_quadForm_trace` : `Q (c x) = Tr (c² a x)` and `Q = Tr ∘ Q_F`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

section TraceLemmas

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Finite F]

/-- Every `K`-linear functional on a finite field extension is `c ↦ Tr (c * s)`. -/
theorem exists_trace_repr (φ : F →ₗ[K] K) : ∃ s : F, ∀ c, φ c = Algebra.trace K F (c * s) := by
  haveI : Finite K := Finite.of_injective _ (FaithfulSMul.algebraMap_injective K F)
  haveI : FiniteDimensional K F := Module.Finite.of_finite
  obtain ⟨s, hs⟩ := (Algebra.traceForm K F).toDual (traceForm_nondegenerate K F)
    |>.surjective φ
  exact ⟨s, fun c => by
    rw [← hs, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, mul_comm]⟩

/-- Nondegeneracy of the trace form: if `Tr (c a) = 0` for all `c` then `a = 0`. -/
theorem trace_nondeg_aux (a : F) (h : ∀ c, Algebra.trace K F (c * a) = 0) : a = 0 := by
  haveI : Finite K := Finite.of_injective _ (FaithfulSMul.algebraMap_injective K F)
  haveI : FiniteDimensional K F := Module.Finite.of_finite
  exact (traceForm_nondegenerate K F).2 a fun c => by
    rw [Algebra.traceForm_apply]; exact h c

/-- In characteristic `2`, `Tr (y ^ 2) = Tr y ^ 2`. -/
theorem trace_sq_char_two [CharP F 2] (y : F) :
    Algebra.trace K F (y ^ 2) = Algebra.trace K F y ^ 2 := by
  haveI : Finite K := Finite.of_injective _ (FaithfulSMul.algebraMap_injective K F)
  apply FaithfulSMul.algebraMap_injective K F
  rw [FiniteField.algebraMap_trace_eq_sum_pow K F (y ^ 2), map_pow (algebraMap K F),
    FiniteField.algebraMap_trace_eq_sum_pow K F y, sum_pow_char 2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- If `Tr (c² a) = 0` for all `c` then `a = 0`. -/
theorem trace_sq_nondeg (a : F) (h : ∀ c, Algebra.trace K F (c ^ 2 * a) = 0) : a = 0 := by
  by_cases h2 : (2 : F) = 0
  · haveI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
    apply trace_nondeg_aux (K := K)
    intro c
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h2)) c
    rw [hr, ← sq]; exact h r
  · apply trace_nondeg_aux (K := K)
    intro c
    have h2K : (2 : K) ≠ 0 := fun h => h2 (by
      rw [← map_ofNat (algebraMap K F) 2, h, map_zero])
    have h1 := h (c + 1)
    have h0 := h 1
    have e : (c + 1) ^ 2 * a = c ^ 2 * a + (2 : K) • (c * a) + a := by
      simp only [Algebra.smul_def, map_ofNat]; ring
    rw [e, map_add, map_add, map_smul] at h1
    rw [one_pow, one_mul] at h0
    rw [h (c), h0, smul_eq_mul] at h1
    simpa [h2K] using h1

end TraceLemmas

section QuadTrace

variable {K F W : Type*} [Field K] [Field F] [Algebra K F] [Finite F] [AddCommGroup W]
  [Module K W] [Module F W] [IsScalarTower K F W]

/-- An element of a finite field extension is determined by the functional `c ↦ Tr (c s)`. -/
theorem eq_of_trace_eq {s s' : F} (h : ∀ c : F, Algebra.trace K F (c * s) = Algebra.trace K F (c * s')) :
    s = s' := by
  have := trace_nondeg_aux (K := K) (s - s') fun c => by rw [mul_sub, map_sub, h c, sub_self]
  exact sub_eq_zero.1 this

/-- The `F`-valued form `h` with `Tr (c * h x y) = b (c x) y`, for an `F`-self-adjoint `K`-form `b`. -/
theorem exists_hform (b : LinearMap.BilinForm K W)
    (hb : ∀ (c : F) x y, b (c • x) y = b x (c • y)) :
    ∃ h : W →ₗ[F] W →ₗ[F] F, ∀ x y (c : F), Algebra.trace K F (c * h x y) = b (c • x) y := by
  let φ : W → W → (F →ₗ[K] K) := fun x y =>
    { toFun := fun c => b (c • x) y
      map_add' := fun c c' => by simp [add_smul]
      map_smul' := fun k c => by simp [smul_assoc] }
  choose h hh using fun x y => exists_trace_repr (φ x y)
  have hh' : ∀ x y (c : F), Algebra.trace K F (c * h x y) = b (c • x) y := fun x y c =>
    (hh x y c).symm
  refine ⟨LinearMap.mk₂ F h ?_ ?_ ?_ ?_, hh'⟩
  · intro x x' y
    apply eq_of_trace_eq (K := K); intro c
    rw [mul_add, map_add, hh', hh', hh', smul_add, map_add, LinearMap.add_apply]
  · intro a x y
    apply eq_of_trace_eq (K := K); intro c
    rw [smul_eq_mul, ← mul_assoc, hh', hh', mul_smul]
  · intro x y y'
    apply eq_of_trace_eq (K := K); intro c
    rw [mul_add, map_add, hh', hh', hh', map_add]
  · intro a x y
    apply eq_of_trace_eq (K := K); intro c
    rw [smul_eq_mul, hh', ← mul_assoc, hh', ← hb, ← mul_smul, mul_comm]

/-- Existence of the `F`-valued "diagonal" `a x` with `Tr (c² a x) = Q (c x)`. -/
theorem exists_traceRepr_quad (Q : QuadraticForm K W)
    (hQ : ∀ (c : F) x y, QuadraticMap.polar Q (c • x) y = QuadraticMap.polar Q x (c • y)) :
    ∃ a : W → F, ∀ x (c : F), Algebra.trace K F (c ^ 2 * a x) = Q (c • x) := by
  haveI : Finite K := Finite.of_injective _ (FaithfulSMul.algebraMap_injective K F)
  obtain ⟨h, hh⟩ := exists_hform (F := F) (QuadraticMap.polarBilin Q) (fun c x y => by
    simpa only [QuadraticMap.polarBilin_apply_apply] using hQ c x y)
  simp only [QuadraticMap.polarBilin_apply_apply] at hh
  have hdiag : ∀ x (c : F), Algebra.trace K F (c ^ 2 * h x x) = 2 • Q (c • x) := by
    intro x c
    rw [sq, hh, mul_smul, hQ c (c • x) x, QuadraticMap.polar_self]
  by_cases h2 : (2 : F) = 0
  · have h2K : (2 : K) = 0 := FaithfulSMul.algebraMap_injective K F (by
      rw [map_ofNat, map_zero]; exact h2)
    haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2K
    haveI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
    have hzero : ∀ x, h x x = 0 := fun x => trace_sq_nondeg (K := K) _ fun c => by
      rw [hdiag, two_nsmul, ← two_mul, h2K, zero_mul]
    let e := (frobeniusEquiv K 2).symm
    have hee : ∀ y, e y ^ 2 = y := fun y => frobenius_apply_frobeniusEquiv_symm K 2 y
    have hek : ∀ k : K, e (k ^ 2) = k := fun k => frobeniusEquiv_symm_apply_frobenius K 2 k
    have hpol : ∀ x (c c' : F), QuadraticMap.polar Q (c • x) (c' • x) = 0 := by
      intro x c c'
      have := hh x (c' • x) c
      rw [map_smul, hzero, smul_zero, mul_zero, map_zero] at this
      exact this.symm
    have key : ∀ x, ∃ s : F, ∀ c : F, e (Q (c • x)) = Algebra.trace K F (c * s) := by
      intro x
      refine exists_trace_repr
        { toFun := fun c => e (Q (c • x))
          map_add' := fun c c' => ?_
          map_smul' := fun k c => ?_ }
      · rw [add_smul, QuadraticMap.map_add Q, hpol, add_zero, map_add]
      · rw [smul_assoc, QuadraticMap.map_smul, smul_eq_mul, map_mul, ← sq, hek, smul_eq_mul,
          RingHom.id_apply]
    choose s hs using key
    refine ⟨fun x => s x ^ 2, fun x c => ?_⟩
    rw [← mul_pow, trace_sq_char_two, ← hs, hee]
  · have h2K : (2 : K) ≠ 0 := fun h => h2 (by
      rw [← map_ofNat (algebraMap K F) 2, h, map_zero])
    refine ⟨fun x => algebraMap K F (2 : K)⁻¹ * h x x, fun x c => ?_⟩
    have e1 : c ^ 2 * (algebraMap K F (2 : K)⁻¹ * h x x) = (2 : K)⁻¹ • (c ^ 2 * h x x) := by
      rw [Algebra.smul_def]; ring
    rw [e1, map_smul, hdiag, smul_eq_mul, nsmul_eq_mul]
    simp [h2K]

/-- An element `s` of a finite field extension is determined by the functional `c ↦ Tr (c² s)`. -/
theorem eq_of_trace_sq_eq {s s' : F}
    (h : ∀ c : F, Algebra.trace K F (c ^ 2 * s) = Algebra.trace K F (c ^ 2 * s')) : s = s' := by
  have := trace_sq_nondeg (K := K) (s - s') fun c => by rw [mul_sub, map_sub, h c, sub_self]
  exact sub_eq_zero.1 this

/-- **`Q = Tr_{F/K} ∘ Q_F`.**  A `K`-quadratic form with `F`-self-adjoint nondegenerate polar form
is the trace of an `F`-quadratic form `Q_F` with nondegenerate polar form; moreover
`Q (c x) = 0` for all `c ∈ F` iff `Q_F x = 0`. -/
theorem exists_quadForm_trace (Q : QuadraticForm K W)
    (hQ : ∀ (c : F) x y, QuadraticMap.polar Q (c • x) y = QuadraticMap.polar Q x (c • y))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ QF : QuadraticForm F W, (∀ x, Algebra.trace K F (QF x) = Q x) ∧
      (QuadraticMap.polarBilin QF).Nondegenerate ∧
      ∀ x, (∀ c : F, Q (c • x) = 0) ↔ QF x = 0 := by
  obtain ⟨a, ha⟩ := exists_traceRepr_quad (F := F) Q hQ
  obtain ⟨h, hh⟩ := exists_hform (F := F) (QuadraticMap.polarBilin Q) (fun c x y => by
    simpa only [QuadraticMap.polarBilin_apply_apply] using hQ c x y)
  simp only [QuadraticMap.polarBilin_apply_apply] at hh
  have hcomp : ∀ x y, a (x + y) = a x + a y + h x y := by
    intro x y
    apply eq_of_trace_sq_eq (K := K); intro d
    have e : d ^ 2 * (a x + a y + h x y) = d ^ 2 * a x + d ^ 2 * a y + (d * d) * h x y := by
      ring
    rw [e, map_add, map_add, hh, ha, ha, ha, smul_add, QuadraticMap.map_add Q, mul_smul,
      ← hQ d (d • x) y]
  let QF : QuadraticForm F W :=
    { toFun := a
      toFun_smul := fun c x => by
        apply eq_of_trace_sq_eq (K := K); intro d
        rw [ha (c • x) d, smul_eq_mul, ← mul_smul, ← ha x (d * c)]
        congr 1; ring
      exists_companion' := ⟨h, hcomp⟩ }
  have hp : ∀ x y, QuadraticMap.polar QF x y = h x y := by
    intro x y
    show a (x + y) - a x - a y = h x y
    rw [hcomp]; ring
  have hh1 : ∀ x y, QuadraticMap.polar Q x y = Algebra.trace K F (h x y) := by
    intro x y
    have := hh x y 1
    rw [one_mul, one_smul] at this
    exact this.symm
  refine ⟨QF, fun x => ?_, ⟨fun x hx => ?_, fun y hy => ?_⟩, fun x => ?_⟩
  · have := ha x 1
    rw [one_pow, one_mul, one_smul] at this
    exact this
  · refine hnd.1 x fun y => ?_
    have := hx y
    rw [QuadraticMap.polarBilin_apply_apply, hp] at this
    rw [QuadraticMap.polarBilin_apply_apply, hh1, this, map_zero]
  · refine hnd.2 y fun x => ?_
    have := hy x
    rw [QuadraticMap.polarBilin_apply_apply, hp] at this
    rw [QuadraticMap.polarBilin_apply_apply, hh1, this, map_zero]
  · constructor
    · intro hz
      exact trace_sq_nondeg (K := K) _ fun c => by
        show Algebra.trace K F (c ^ 2 * a x) = 0
        rw [ha]; exact hz c
    · intro hz c
      rw [← ha]
      show Algebra.trace K F (c ^ 2 * a x) = 0
      have : a x = 0 := hz
      rw [this, mul_zero, map_zero]

end QuadTrace

end NikolovSegal.MS.Forms
