module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadColim
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Free

set_option maxSynthPendingDepth 3

/-!
# The integral closure of `A` in `A ⊗_k Ω` is `A` (`k` algebraically closed)
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {S : Type u} [CommRing S] [Algebra k S]

/-- the coordinate extraction `Λ_λ : A ⊗ S → S` for `λ : A → k`. -/
def coordMap (l : A →ₗ[k] k) : A ⊗[k] S →ₗ[k] S :=
  (TensorProduct.lid k S).toLinearMap ∘ₗ LinearMap.rTensor S l

@[simp] theorem coordMap_tmul (l : A →ₗ[k] k) (a : A) (s : S) :
    coordMap l (a ⊗ₜ[k] s) = l a • s := by
  simp [coordMap]

/-- evaluation at a point `p : S → k`, `A ⊗ S → A`. -/
def evalPt (p : S →ₐ[k] k) : A ⊗[k] S →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k A) p)

@[simp] theorem evalPt_tmul (p : S →ₐ[k] k) (a : A) (s : S) :
    evalPt p (a ⊗ₜ[k] s) = p s • a := by
  simp [evalPt]

theorem coordMap_evalPt (l : A →ₗ[k] k) (p : S →ₐ[k] k) (z : A ⊗[k] S) :
    l (evalPt p z) = p (coordMap l z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a s => simp [mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

theorem eq_zero_of_coordMap [Module.Free k A] (z : A ⊗[k] S)
    (h : ∀ l : A →ₗ[k] k, coordMap l z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis k A
  let e : A ⊗[k] S ≃ₗ[k] (Module.Free.ChooseBasisIndex k A →₀ S) :=
    (LinearEquiv.rTensor S b.repr).trans (finsuppScalarLeft k S _)
  have he : ∀ w : A ⊗[k] S, ∀ i, e w i = coordMap (b.coord i) w := by
    intro w i
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a s => simp [e, b, Module.Basis.coord]
    | add x y hx hy => simp [map_add, hx, hy]
  have : e z = 0 := by
    ext i
    rw [he, h]
    rfl
  exact e.injective (by simpa using this)

theorem exists_point_ne_zero [IsAlgClosed k] [IsDomain S] [Algebra.FiniteType k S] (c : S)
    (hc : c ≠ 0) : ∃ p : S →ₐ[k] k, p c ≠ 0 := by
  let T := Localization.Away c
  haveI : Nontrivial T :=
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hc)).nontrivial
  haveI : Algebra.FiniteType S T := inferInstance
  haveI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  obtain ⟨q⟩ := exists_algHom_of_finiteType k T
  refine ⟨q.comp (IsScalarTower.toAlgHom k S T), ?_⟩
  have hu : IsUnit (algebraMap S T c) := IsLocalization.Away.algebraMap_isUnit c
  have := hu.map q
  simpa using this.ne_zero

theorem evalPt_algebraMap (p : S →ₐ[k] k) (a : A) : evalPt p (algebraMap A (A ⊗[k] S) a) = a := by
  rw [Algebra.TensorProduct.algebraMap_apply]
  simp

open Polynomial in
theorem integral_tensor_fg [IsAlgClosed k] [IsDomain A] [IsDomain S] [Algebra.FiniteType k S]
    (y : A ⊗[k] S) (P : A[X]) (hP : P.Monic)
    (hy : P.eval₂ (algebraMap A (A ⊗[k] S)) y = 0) : ∃ r : A, y = algebraMap A (A ⊗[k] S) r := by
  classical
  let R : Finset A := P.roots.toFinset
  have hE : ∀ p : S →ₐ[k] k, evalPt p y ∈ R := by
    intro p
    have h1 := Polynomial.hom_eval₂ P (algebraMap A (A ⊗[k] S)) (evalPt p).toRingHom y
    have h2 : (evalPt (A := A) p).toRingHom.comp (algebraMap A (A ⊗[k] S)) = RingHom.id A := by
      ext a; exact evalPt_algebraMap p a
    rw [h2, hy] at h1
    simp only [map_zero] at h1
    rw [Polynomial.eval₂_id] at h1
    simp only [R, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP.ne_zero).mpr h1.symm
  by_contra hne
  push Not at hne
  have hl : ∀ r : A, ∃ l : A →ₗ[k] k, coordMap l (y - algebraMap A (A ⊗[k] S) r) ≠ 0 := by
    intro r
    by_contra hcon
    push Not at hcon
    exact hne r (sub_eq_zero.mp (eq_zero_of_coordMap _ hcon))
  choose lf hlf using hl
  let c : S := ∏ r ∈ R, coordMap (lf r) (y - algebraMap A (A ⊗[k] S) r)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r _ => hlf r)
  obtain ⟨p, hp⟩ := exists_point_ne_zero (k := k) c hc
  have hpc : ∏ r ∈ R, p (coordMap (lf r) (y - algebraMap A (A ⊗[k] S) r)) ≠ 0 := by
    rw [← map_prod]; exact hp
  have hr := hE p
  have := Finset.prod_ne_zero_iff.mp hpc _ hr
  apply this
  rw [← coordMap_evalPt, map_sub, evalPt_algebraMap, sub_self, map_zero]

open Polynomial in
/-- **The integral closure of `A` in `A ⊗_k Ω` is `A`** (`k` algebraically closed, `A` a domain). -/
theorem integral_tensor [IsAlgClosed k] [IsDomain A] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (y : A ⊗[k] Ω) (hy : IsIntegral A y) : ∃ r : A, y = algebraMap A (A ⊗[k] Ω) r := by
  obtain ⟨S, y₀, hy₀⟩ := tensorCocone_surj k A Ω y
  obtain ⟨P, hP, hPy⟩ := hy
  let ι : A ⊗[k] S.1 →ₐ[k] A ⊗[k] Ω := Algebra.TensorProduct.map (AlgHom.id k A) S.1.val
  have hι : Function.Injective ι := tensorCocone_injective k A Ω S
  have hyι : ι y₀ = y := hy₀
  have h1 : ι (P.eval₂ (algebraMap A (A ⊗[k] S.1)) y₀) = 0 := by
    have := Polynomial.hom_eval₂ P (algebraMap A (A ⊗[k] S.1)) ι.toRingHom y₀
    have h2 : ι.toRingHom.comp (algebraMap A (A ⊗[k] S.1)) = algebraMap A (A ⊗[k] Ω) := by
      ext a; simp [ι]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    simp only [AlgHom.toRingHom_eq_coe] at h2
    rw [h2, hyι]
    exact hPy
  have h3 : P.eval₂ (algebraMap A (A ⊗[k] S.1)) y₀ = 0 := hι (by rw [h1, map_zero])
  haveI : IsDomain S.1 := inferInstance
  haveI : Algebra.FiniteType k S.1 := (Subalgebra.fg_iff_finiteType _).mp S.2
  obtain ⟨r, hr⟩ := integral_tensor_fg y₀ P hP h3
  refine ⟨r, ?_⟩
  rw [← hyι, hr]
  simp [ι]

end KLOS.Descent
end
