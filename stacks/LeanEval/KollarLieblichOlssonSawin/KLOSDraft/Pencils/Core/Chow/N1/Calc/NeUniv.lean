module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.NeUnivAux

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `bs_ne_univ` for the forms calculus
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- The `K`-linear extension of a `k`-linear functional on `k[x]` to `K[x]`. -/
def extFun (K : Type u) [Field K] [Algebra k K] (φ : Poly m k →ₗ[k] k) : Poly m K →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ LinearMap.baseChange K φ ∘ₗ
    (MvPolynomial.algebraTensorAlgEquiv k K (σ := Fin (m + 1))).symm.toLinearEquiv.toLinearMap

theorem extFun_map (K : Type u) [Field K] [Algebra k K] (φ : Poly m k →ₗ[k] k) (v : Poly m k) :
    extFun K φ (MvPolynomial.map (algebraMap k K) v) = algebraMap k K (φ v) := by
  simp [extFun, MvPolynomial.algebraTensorAlgEquiv_symm_map, Algebra.algebraMap_eq_smul_one]

/-- A nonzero row gives a form outside the `K`-span of `J_t`. -/
theorem formOf_notMem_span (ι : X ⟶ PS m k) (t : ℕ) (K : Type u) [Field K] [Algebra k K]
    (c : Fin (Mt ι t) → K) (hc : c ≠ 0) :
    formOf ι t K c ∉ Submodule.span K
      (Set.range fun G : Jt ι t => MvPolynomial.map (algebraMap k K) ((G : Vt m t k) : Poly m k)) := by
  -- coordinates of the projection onto `W_t` along `J_t`
  let L : Vt m t k →ₗ[k] (Fin (Mt ι t) → k) :=
    (bW ι t).equivFun.toLinearMap ∘ₗ
      Submodule.projectionOnto (Wt ι t) (Jt ι t) (isCompl_Wt ι t).symm
  obtain ⟨P, hP⟩ := LinearMap.exists_extend L
  have hPv : ∀ v : Vt m t k, P (v : Poly m k) = L v := fun v => by
    simpa using LinearMap.congr_fun hP v
  intro hmem
  have key : ∀ j, extFun K ((LinearMap.proj j : (Fin (Mt ι t) → k) →ₗ[k] k) ∘ₗ P)
      (formOf ι t K c) = c j := by
    intro j
    simp only [formOf, map_sum, MvPolynomial.C_mul', map_smul, extFun_map]
    rw [Finset.sum_eq_single j]
    · have hL : L (((bW ι t j : Wt ι t) : Vt m t k)) = Pi.single j 1 := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [Submodule.projectionOnto_apply_left (isCompl_Wt ι t).symm]
        funext l; rw [(bW ι t).equivFun_self j l]; simp [Pi.single_apply, eq_comm]
      simp only [LinearMap.comp_apply]; rw [hPv, hL]; simp
    · intro i _ hij
      have hL : L (((bW ι t i : Wt ι t) : Vt m t k)) = Pi.single i 1 := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [Submodule.projectionOnto_apply_left (isCompl_Wt ι t).symm]
        funext l; rw [(bW ι t).equivFun_self i l]; simp [Pi.single_apply, eq_comm]
      simp only [LinearMap.comp_apply]; rw [hPv, hL]; simp [Pi.single_apply, Ne.symm hij]
    · simp
  have hzero : ∀ j, extFun K ((LinearMap.proj j : (Fin (Mt ι t) → k) →ₗ[k] k) ∘ₗ P)
      (formOf ι t K c) = 0 := by
    intro j
    refine Submodule.span_induction (p := fun x _ => extFun K ((LinearMap.proj j : (Fin (Mt ι t) → k) →ₗ[k] k) ∘ₗ P) x = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨G, rfl⟩
      rw [extFun_map]
      have h0 : L (G : Vt m t k) = 0 := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [(Submodule.projectionOnto_apply_eq_zero_iff (isCompl_Wt ι t).symm).2 G.2]
        simp
      simp [LinearMap.comp_apply, hPv, h0]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  exact hc (funext fun j => by rw [← key j, hzero j]; rfl)

theorem formOf_isHomogeneous (ι : X ⟶ PS m k) (t : ℕ) (K : Type u) [Field K] [Algebra k K]
    (c : Fin (Mt ι t) → K) :
    formOf ι t K c ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 := (MvPolynomial.isHomogeneous_C (Fin (m + 1)) (c i)).mul
    (((MvPolynomial.mem_homogeneousSubmodule (σ := Fin (m + 1)) (R := k) t _).1
      (bW ι t i : Wt ι t).1.2).map (algebraMap k K))
  simpa using h1

/-- **(V1)** a nonzero row over a field `K ⊇ k` has a form not vanishing on all of `X_K`
(`X` geometrically reduced, `J_t(X_K) = J_t(X) ⊗ K`). -/
theorem bs_ne_univ_aux [CharZero k] (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m) (hred : ∀ (K : Type u) [Field K] [Algebra k K],
      IsReduced (XA f K)) (t : ℕ)
    (K : Type u) [Field K] [Algebra k K] (c : Fin (Mt ι t) → K) (hc : c ≠ 0) :
    Bs ι hf t K c ≠ Set.univ := by
  intro h
  exact formOf_notMem_span ι t K c hc
    (mem_span_Jt_of_forall_mem_ptA ι hι hf K (hred K) t _ (formOf_isHomogeneous ι t K c)
      fun w => (h ▸ Set.mem_univ w : w ∈ Bs ι hf t K c))

end KLOS.Chow.N1.Calc

end
