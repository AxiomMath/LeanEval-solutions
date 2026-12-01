module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadAVDiagram
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.TensorProduct.Free

set_option maxSynthPendingDepth 3

/-!
# Bookkeeping for the norm base polynomial of `descend_constantPair`

* `exists_descent_element`: an element of `K ⊗[k] A` (`K/k` algebraic) comes from `k₁ ⊗[k] A` for a
  finite subextension `k₁ ⊆ K`.
* `exists_dvd_algebraMap`: for `k₁/k` finite and `f₁ ≠ 0` in the domain `k₁ ⊗[k] A`, the norm gives
  `g ≠ 0` in `A` with `f₁ ∣ g`.
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent

section Descent

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (A : Type u) [CommRing A] [Algebra k A]

theorem map_val_map_inclusion (E F : IntermediateField k K) (h : E ≤ F) (y : E ⊗[k] A) :
    Algebra.TensorProduct.map (F.val : F →ₐ[k] K) (AlgHom.id k A)
        (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k A) y) =
      Algebra.TensorProduct.map (E.val : E →ₐ[k] K) (AlgHom.id k A) y := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  congr 2

theorem exists_descent_element (x : K ⊗[k] A) :
    ∃ (k₁ : IntermediateField k K) (_ : FiniteDimensional k k₁) (y : k₁ ⊗[k] A),
      Algebra.TensorProduct.map (k₁.val : k₁ →ₐ[k] K) (AlgHom.id k A) y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, 0, map_zero _⟩
  | tmul w a =>
    refine ⟨IntermediateField.adjoin k {w},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic w).isIntegral,
      ⟨w, IntermediateField.mem_adjoin_simple_self k w⟩ ⊗ₜ a, rfl⟩
  | add x x' hx hx' =>
    obtain ⟨k₁, h₁, y, hy⟩ := hx
    obtain ⟨k₂, h₂, y', hy'⟩ := hx'
    let s : FinSub k K := finSubSup k K ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨s.1, s.2, Algebra.TensorProduct.map (IntermediateField.inclusion
        (le_finSubSup_left k K ⟨k₁, h₁⟩ ⟨k₂, h₂⟩)) (AlgHom.id k A) y +
      Algebra.TensorProduct.map (IntermediateField.inclusion
        (le_finSubSup_right k K ⟨k₁, h₁⟩ ⟨k₂, h₂⟩)) (AlgHom.id k A) y', ?_⟩
    rw [map_add, map_val_map_inclusion, map_val_map_inclusion, hy, hy']

end Descent

section Norm

open Polynomial

/-- an element of a finite free algebra divides (the image of) its norm. -/
theorem dvd_algebraMap_norm (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] (x : B) : x ∣ algebraMap R B (Algebra.norm R x) := by
  set φ : B →ₗ[R] B := Algebra.lmul R B x with hφ
  have hCH := LinearMap.aeval_self_charpoly φ
  have hdet : Algebra.norm R x = (-1) ^ Module.finrank R B * φ.charpoly.coeff 0 := by
    rw [Algebra.norm_apply]; exact LinearMap.det_eq_sign_charpoly_coeff φ
  obtain ⟨q, hq⟩ : (X : R[X]) ∣ φ.charpoly - C (φ.charpoly.coeff 0) :=
    Polynomial.X_dvd_iff.2 (by simp)
  have hc : φ.charpoly = X * q + C (φ.charpoly.coeff 0) := by
    rw [← hq]; ring
  rw [hc] at hCH
  have h1 := LinearMap.congr_fun hCH 1
  simp only [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.zero_apply, Module.algebraMap_end_apply] at h1
  have h2 : algebraMap R B (φ.charpoly.coeff 0) = x * (-(aeval φ q) 1) := by
    have : φ ((aeval φ q) 1) = x * (aeval φ q) 1 := by simp [hφ]
    rw [this] at h1
    rw [mul_neg]; simp only [Algebra.algebraMap_eq_smul_one]
    linear_combination h1
  rw [hdet, map_mul, h2, map_pow, map_neg, map_one]
  exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _

/-- the norm form, in `A ⊗[k] k₁`. -/
theorem exists_dvd_algebraMap_left {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]
    [FiniteDimensional k k₁] (A : Type u) [CommRing A] [Algebra k A] [IsDomain A]
    [IsDomain (A ⊗[k] k₁)] (f : A ⊗[k] k₁) (hf : f ≠ 0) :
    ∃ g : A, g ≠ 0 ∧ ∃ h : A ⊗[k] k₁, f * h = algebraMap A (A ⊗[k] k₁) g := by
  refine ⟨Algebra.norm A f, (Algebra.norm_ne_zero_iff).2 hf, ?_⟩
  exact dvd_algebraMap_norm A (A ⊗[k] k₁) f |>.imp fun h hh => hh.symm

/-- **(N-b)** For `k₁/k` finite and `f₁ ≠ 0` in the domain `k₁ ⊗[k] A`, there is `g ≠ 0` in `A`
with `f₁ ∣ g` in `k₁ ⊗[k] A`. -/
theorem exists_dvd_algebraMap {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]
    [FiniteDimensional k k₁] (A : Type u) [CommRing A] [Algebra k A] [IsDomain A]
    [IsDomain (k₁ ⊗[k] A)] (f₁ : k₁ ⊗[k] A) (hf : f₁ ≠ 0) :
    ∃ g : A, g ≠ 0 ∧ ∃ h : k₁ ⊗[k] A, f₁ * h = Algebra.TensorProduct.includeRight g := by
  let e : k₁ ⊗[k] A ≃ₐ[k] A ⊗[k] k₁ := Algebra.TensorProduct.comm k k₁ A
  haveI : IsDomain (A ⊗[k] k₁) :=
    Function.Injective.isDomain (e.symm : A ⊗[k] k₁ →+* k₁ ⊗[k] A) e.symm.injective
  obtain ⟨g, hg, h, hh⟩ := exists_dvd_algebraMap_left A (e f₁) (by simpa using hf)
  refine ⟨g, hg, e.symm h, ?_⟩
  apply e.injective
  simpa [e] using hh

instance isDomain_tensor_polynomial (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] :
    IsDomain (k₁ ⊗[k] k[X]) :=
  Function.Injective.isDomain ((polyEquivTensor k k₁).symm : k₁ ⊗[k] k[X] →+* k₁[X])
    (polyEquivTensor k k₁).symm.injective

/-- **(N-b)** for `A = k[X]`. -/
theorem exists_dvd_algebraMap_polynomial {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]
    [FiniteDimensional k k₁] (f₁ : k₁ ⊗[k] k[X]) (hf : f₁ ≠ 0) :
    ∃ g : k[X], g ≠ 0 ∧ ∃ h : k₁ ⊗[k] k[X], f₁ * h = Algebra.TensorProduct.includeRight g :=
  exists_dvd_algebraMap k[X] f₁ hf

end Norm

end KLOS.Descent

end
