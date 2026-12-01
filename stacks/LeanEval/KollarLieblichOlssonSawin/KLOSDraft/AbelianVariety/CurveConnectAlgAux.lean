module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Algebraic auxiliaries for connecting points by curves

Commutative-algebra input for the curve-connectedness arguments on abelian varieties: two `k`-points
of a finitely generated algebra over an algebraically closed field `k` with the same kernel agree,
every maximal ideal is the kernel of a `k`-point, and the line through two points of `kˢ` is a
`k`-algebra map `k[x₁..xₛ] → k[t]`. These are combined to build a curve through given points.

## Main results
* `KLOS.AV.algHom_eq_of_ker_eq` : two `k`-algebra maps to `k` with the same kernel are equal.
* `KLOS.AV.exists_algHom_ker_eq` : maximal ideals are kernels of `k`-points (Nullstellensatz).
* `KLOS.AV.lineMap` : the line through `u₀` and `u` as a map `k[x₁..xₛ] → k[t]`.
* `KLOS.AV.exists_curve_through` : for a finite injective `g : k[x₁..xₛ] → R`, a point `w₀` of `R`
  and a point `u` of `kˢ`, there is a prime `𝔭` with `dim R/𝔭 ≤ 1` and a point `w` of `R/𝔭` over `u`,
  lying on a curve through `w₀`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.AV

/-- Two `k`-algebra maps to `k` with the same kernel agree. -/
theorem algHom_eq_of_ker_eq {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (h₁ h₂ : A →ₐ[k] k) (h : RingHom.ker h₁ = RingHom.ker h₂) : h₁ = h₂ := by
  ext a
  have : a - algebraMap k A (h₂ a) ∈ RingHom.ker h₂ := by simp [RingHom.mem_ker]
  rw [← h] at this
  simp [RingHom.mem_ker, sub_eq_zero] at this
  simpa using this

/-- Maximal ideals of a finitely generated algebra over an algebraically closed field are kernels
of `k`-points. -/
theorem exists_algHom_ker_eq {k : Type u} [Field k] [IsAlgClosed k] {R : Type*} [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (M : Ideal R) [M.IsMaximal] :
    ∃ w : R →ₐ[k] k, RingHom.ker w = M := by
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  have hb : Function.Bijective (algebraMap k (R ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ M)
  let e : k ≃ₐ[k] (R ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ M)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- Existence of a nonzero element of the normalization subring in `f R`. -/
theorem exists_ne_zero_mem_span {k : Type u} [Field k] {A R : Type*} [CommRing A] [CommRing R]
    [IsDomain R] [Algebra A R] [Nontrivial A] [Algebra.IsIntegral A R] (f : R) (hf : f ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ ∃ h : R, algebraMap A R c = f * h := by
  have := Ideal.comap_ne_bot_of_integral_mem (R := A) (I := Ideal.span {f}) hf
    (Ideal.subset_span rfl) (Algebra.IsIntegral.isIntegral f)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hc)
  exact ⟨c, hc0, h, by rw [← hh, mul_comm]⟩


open Polynomial in
/-- The line through `u₀` and `u` as a `k`-algebra map `k[x₁..x_s] → k[t]`. -/
def lineMap {k : Type u} [Field k] {s : ℕ} (u₀ u : Fin s → k) :
    MvPolynomial (Fin s) k →ₐ[k] k[X] :=
  MvPolynomial.aeval (fun j => algebraMap k k[X] (u₀ j) + algebraMap k k[X] (u j - u₀ j) * X)

open Polynomial in
theorem lineMap_eval_zero {k : Type u} [Field k] {s : ℕ} (u₀ u : Fin s → k) :
    (Polynomial.aeval (0 : k)).comp (lineMap u₀ u) = MvPolynomial.aeval u₀ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [lineMap]

open Polynomial in
theorem lineMap_eval_one {k : Type u} [Field k] {s : ℕ} (u₀ u : Fin s → k) :
    (Polynomial.aeval (1 : k)).comp (lineMap u₀ u) = MvPolynomial.aeval u := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [lineMap]

open Polynomial in
theorem lineMap_surjective {k : Type u} [Field k] {s : ℕ} (u₀ u : Fin s → k) (i : Fin s)
    (hi : u i ≠ u₀ i) : Function.Surjective (lineMap u₀ u) := by
  have hX : (X : k[X]) ∈ (lineMap u₀ u).range := by
    refine ⟨algebraMap k _ (u i - u₀ i)⁻¹ * (MvPolynomial.X i - algebraMap k _ (u₀ i)), ?_⟩
    have hd : u i - u₀ i ≠ 0 := sub_ne_zero.2 hi
    show lineMap u₀ u _ = X
    simp only [map_mul, map_sub, AlgHom.commutes, lineMap, MvPolynomial.aeval_X, map_add]
    rw [add_sub_cancel_left, ← map_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (lineMap u₀ u).range.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact (lineMap u₀ u).range.mul_mem ((lineMap u₀ u).range.algebraMap_mem a) ((lineMap u₀ u).range.pow_mem hX n)


open Polynomial in
theorem exists_curve_through {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R]
    [Algebra k R] [IsDomain R] [Algebra.FiniteType k R] {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] R) (hg : Function.Injective g) (hfin : g.Finite)
    (w₀ : R →ₐ[k] k) (u : Fin s → k) (hu : w₀.comp g ≠ MvPolynomial.aeval u) :
    ∃ (w : R →ₐ[k] k) (𝔭 : Ideal R), 𝔭.IsPrime ∧ ringKrullDim (R ⧸ 𝔭) ≤ 1 ∧
      𝔭 ≤ RingHom.ker w₀ ∧ 𝔭 ≤ RingHom.ker w ∧ w.comp g = MvPolynomial.aeval u := by
  classical
  letI : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin s) k) R :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])
  haveI : Module.Finite (MvPolynomial (Fin s) k) R := hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) R := inferInstance
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) R := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  haveI : IsIntegrallyClosed (MvPolynomial (Fin s) k) := inferInstance
  haveI : Algebra.HasGoingDown (MvPolynomial (Fin s) k) R := inferInstance
  set u₀ : Fin s → k := fun j => w₀ (g (MvPolynomial.X j)) with hu₀
  have hw0 : w₀.comp g = MvPolynomial.aeval u₀ := MvPolynomial.algHom_ext (by intro j; simp [u₀])
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ u₀ i := by
    by_contra! h
    apply hu
    rw [hw0]
    congr
    funext j
    exact (h j).symm
  set φ := lineMap u₀ u with hφ
  have hφs : Function.Surjective φ := lineMap_surjective u₀ u i hi
  have hAφ : ∀ x, φ x = 0 → ∀ a : k, (Polynomial.aeval a) (φ x) = 0 := by
    intro x hx a; simp [hx]
  let I : Ideal (MvPolynomial (Fin s) k) := RingHom.ker φ.toRingHom
  haveI hIprime : I.IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker w₀).IsPrime := RingHom.ker_isPrime _
  have hIle : I ≤ Ideal.under (MvPolynomial (Fin s) k) (RingHom.ker w₀) := by
    intro x hx
    have hx' : φ x = 0 := hx
    have h2 : MvPolynomial.aeval u₀ x = 0 := by
      rw [← lineMap_eval_zero u₀ u, AlgHom.comp_apply]
      rw [hφ] at hx'
      rw [hx', map_zero]
    show w₀ (g x) = 0
    rw [← AlgHom.comp_apply, hw0]
    exact h2
  haveI : (Ideal.under (MvPolynomial (Fin s) k) (RingHom.ker w₀)).IsPrime := inferInstance
  obtain ⟨P, hPle, hPprime, hPlies⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := I)
      (q := Ideal.under (MvPolynomial (Fin s) k) (RingHom.ker w₀)) (RingHom.ker w₀) hIle
  have hPI : Ideal.under (MvPolynomial (Fin s) k) P = I := hPlies.over.symm
  haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) (R ⧸ P) := inferInstance
  have hker : RingHom.ker (algebraMap (MvPolynomial (Fin s) k) (R ⧸ P)) = I := by
    rw [← hPI]
    ext x
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  let mu : Ideal (MvPolynomial (Fin s) k) := RingHom.ker (MvPolynomial.aeval u).toRingHom
  haveI hmu : mu.IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro a
    exact ⟨MvPolynomial.C a, by simp⟩
  have hIm : RingHom.ker (algebraMap (MvPolynomial (Fin s) k) (R ⧸ P)) ≤ mu := by
    rw [hker]
    intro x hx
    have hx' : φ x = 0 := hx
    show MvPolynomial.aeval u x = 0
    rw [← lineMap_eval_one u₀ u, AlgHom.comp_apply]
    rw [hφ] at hx'
    rw [hx', map_zero]
  obtain ⟨Q, hQprime, hQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R ⧸ P) mu hIm
  have hQmax : Q.IsMaximal := by
    apply Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := MvPolynomial (Fin s) k)
    rw [hQ]; exact hmu
  let M : Ideal R := Q.comap (Ideal.Quotient.mk P)
  haveI : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨w, hw⟩ := exists_algHom_ker_eq (k := k) M
  have hPM : P ≤ M := by
    intro x hx
    show Ideal.Quotient.mk P x ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact Q.zero_mem
  have hwg : w.comp g = MvPolynomial.aeval u := by
    apply algHom_eq_of_ker_eq
    ext x
    have h1 : w (g x) = 0 ↔ g x ∈ M := by rw [← hw]; rfl
    have h2 : g x ∈ M ↔ x ∈ mu := by rw [← hQ]; rfl
    simp only [RingHom.mem_ker, AlgHom.comp_apply]
    rw [h1, h2]
    rfl
  refine ⟨w, P, hPprime, ?_, hPle, hw ▸ hPM, hwg⟩
  have hφs' : Function.Surjective φ.toRingHom := hφs
  have hrinv : Function.RightInverse (Function.surjInv hφs') φ.toRingHom :=
    Function.rightInverse_surjInv hφs'
  let ψ : k[X] →+* (R ⧸ P) :=
    RingHom.liftOfRightInverse φ.toRingHom (Function.surjInv hφs') hrinv
      ⟨algebraMap (MvPolynomial (Fin s) k) (R ⧸ P), hker.ge⟩
  have hψ : ψ.comp φ.toRingHom = algebraMap (MvPolynomial (Fin s) k) (R ⧸ P) :=
    RingHom.liftOfRightInverse_comp φ.toRingHom _ hrinv _
  letI : Algebra (MvPolynomial (Fin s) k) k[X] := φ.toRingHom.toAlgebra
  letI : Algebra k[X] (R ⧸ P) := ψ.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin s) k) k[X] (R ⧸ P) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [← hψ]; rfl)
  haveI : Algebra.IsIntegral k[X] (R ⧸ P) :=
    Algebra.IsIntegral.tower_top (MvPolynomial (Fin s) k)
  haveI : Ring.DimensionLEOne (R ⧸ P) := Ring.DimensionLEOne.of_isIntegral k[X] (R ⧸ P)
  exact (Ring.krullDimLE_iff).1 inferInstance

end KLOS.AV
end
