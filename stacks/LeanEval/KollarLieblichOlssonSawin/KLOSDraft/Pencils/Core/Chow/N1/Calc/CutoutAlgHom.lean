module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgDefs

set_option maxSynthPendingDepth 3

/-!
# Homogeneous components of `Σ_j c_j(y) ũ^j`

For linear forms `y`, a linear form `u` and `M ∈ K[Y][Z]`, the degree-`s` component of
`Σ_j c_j(y) u^j` is `Σ_{j ≤ s} (c_j)_{s-j}(y) u^j`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {m : ℕ}

open MvPolynomial in
theorem homogeneousComponent_mul_hom {σ : Type*} (g φ : MvPolynomial σ K) {e : ℕ}
    (hφ : φ.IsHomogeneous e) (s : ℕ) :
    homogeneousComponent s (g * φ) = if e ≤ s then homogeneousComponent (s - e) g * φ else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ K) s (a := g) (i := e)
    ((MvPolynomial.mem_homogeneousSubmodule e φ).2 hφ)
  have hc : ∀ (f : MvPolynomial σ K) (n : ℕ),
      ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ K) f n : _) :
        MvPolynomial σ K) = homogeneousComponent n f :=
    fun f n => MvPolynomial.decomposition.decompose'_apply f n
  rw [hc, hc] at h
  exact h


open MvPolynomial in
theorem aeval_homogeneousComponent {n : ℕ} (y : Fin n → Poly m K) (hy : ∀ i, (y i).IsHomogeneous 1)
    (f : MvPolynomial (Fin n) K) (k : ℕ) :
    aeval y (homogeneousComponent k f) = homogeneousComponent k (aeval y f) := by
  classical
  conv_rhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  have hmem : ∀ i, aeval y (homogeneousComponent i f) ∈ homogeneousSubmodule (Fin (m + 1)) K i :=
    fun i => by
      rw [mem_homogeneousSubmodule]
      simpa using (homogeneousComponent_isHomogeneous i f).aeval y hy
  simp_rw [homogeneousComponent_of_mem (hmem _)]
  by_cases hk : k ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_ite_eq]
    simp [hk]
  · have : homogeneousComponent k f = 0 := by
      apply homogeneousComponent_eq_zero
      simpa using hk
    simp [this, hk]


open MvPolynomial in
/-- The weight-`s` part of `M ∈ K[Y][Z]` (`deg Yᵢ = deg Z = 1`): `Σ_{j ≤ s} (c_j)_{s-j} Z^j`. -/
def wcomp {n : ℕ} (s : ℕ) (M : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial (MvPolynomial (Fin n) K) :=
  ∑ j ∈ Finset.range (s + 1), Polynomial.monomial j (homogeneousComponent (s - j) (M.coeff j))

open MvPolynomial in
theorem component_eval₂ {n : ℕ} (y : Fin n → Poly m K) (hy : ∀ i, (y i).IsHomogeneous 1)
    (u : Poly m K) (hu : u.IsHomogeneous 1) (M : Polynomial (MvPolynomial (Fin n) K)) (s : ℕ) :
    homogeneousComponent s (Polynomial.eval₂ (aeval y : MvPolynomial (Fin n) K →ₐ[K] Poly m K).toRingHom u M) =
      Polynomial.eval₂ (aeval y : MvPolynomial (Fin n) K →ₐ[K] Poly m K).toRingHom u (wcomp s M) := by
  classical
  set ψ := (aeval y : MvPolynomial (Fin n) K →ₐ[K] Poly m K) with hψ
  set N := M.natDegree
  set T : ℕ → Poly m K := fun j => ψ (homogeneousComponent (s - j) (M.coeff j)) * u ^ j with hT
  have hup : ∀ j, (u ^ j).IsHomogeneous j := fun j => by simpa using hu.pow j
  have h1 : Polynomial.eval₂ ψ.toRingHom u M =
      ∑ j ∈ Finset.range (N + s + 1), ψ (M.coeff j) * u ^ j :=
    Polynomial.eval₂_eq_sum_range' _ (by omega : N < N + s + 1) u
  have hL : homogeneousComponent s (Polynomial.eval₂ ψ.toRingHom u M) =
      ∑ j ∈ Finset.range (N + s + 1), if j ≤ s then T j else 0 := by
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [homogeneousComponent_mul_hom _ _ (hup j) s]
    split_ifs
    · rw [← aeval_homogeneousComponent y hy]
    · rfl
  have hR : Polynomial.eval₂ ψ.toRingHom u (wcomp s M) = ∑ j ∈ Finset.range (s + 1), T j := by
    unfold wcomp
    rw [Polynomial.eval₂_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial]; rfl
  rw [hL, hR, ← Finset.sum_filter]
  congr 1
  ext j
  simp
  omega

end KLOS.Chow.N1.Calc.Emb

end
