module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3GL16K
public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# `Herm₃` fixed-point-freeness of `diag(B, B^{-*})`

`B` is the companion matrix of `x³ + ωx² + 1` over `GF16` (order 21).  The `K`-linear map
`X ↦ B X B^* - X` of `3 × 3` matrices has trivial kernel (eigenvalue products `λ_i σ(λ_j) ≠ 1`);
certified by an explicit inverse `N16` of its `9 × 9` matrix, checked by `decide +kernel`.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix CFSG.LeanEval.Ore.SUn

/-- `x ↦ x⁴` on `GF16` -/
@[expose] def frob16 (x : GF16) : GF16 := x * x * (x * x)

/-- `(B^{σ})ᵀ` -/
@[expose] def Bs16 : Matrix (Fin 3) (Fin 3) GF16 := (B16.map frob16)ᵀ

/-- the `9 × 9` matrix of `X ↦ B X B^* - X` -/
@[expose] def M16 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) GF16 :=
  Matrix.of fun p q => B16 p.1 q.1 * Bs16 q.2 p.2 - (if p = q then 1 else 0)

@[expose] def N16list : List ℕ := [7, 6, 1, 6, 6, 6, 1, 6, 6, 6, 7, 6, 1, 6, 6, 1, 1, 6, 6, 1, 1, 6, 6, 1, 6, 6, 6, 6, 1, 1, 7, 6, 1, 6, 6, 6, 7, 6, 1, 6, 7, 6, 1, 6, 6, 1, 1, 0, 6, 1, 1, 6, 6, 1, 6, 6, 6, 1, 6, 6, 1, 1, 6, 1, 6, 6, 1, 1, 6, 0, 1, 1, 6, 6, 1, 6, 6, 6, 1, 6, 6]

/-- its inverse -/
@[expose] def N16 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) GF16 :=
  Matrix.of fun p q => GF16.ofN (N16list.getD ((p.1.val * 3 + p.2.val) * 9 + (q.1.val * 3 + q.2.val)) 0)

set_option maxRecDepth 1000000 in
theorem N16_mul_M16 : N16 * M16 = 1 := by
  unfold N16 M16 N16list Bs16 B16 frob16
  decide +kernel

theorem M16_mulVec (X : Matrix (Fin 3) (Fin 3) GF16) (p : Fin 3 × Fin 3) :
    (M16 *ᵥ fun q => X q.1 q.2) p = (B16 * X * Bs16 - X) p.1 p.2 := by
  simp only [M16, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, sub_mul,
    Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∑ x, ∑ y, (if p = (x, y) then (1 : GF16) else 0) * X x y = X p.1 p.2 := by
    obtain ⟨a, b⟩ := p
    simp [Prod.ext_iff, ite_and, Finset.sum_ite_eq]
  have h2 : ∑ x, ∑ y, B16 p.1 x * Bs16 y p.2 * X x y =
      ∑ j, (∑ j1, B16 p.1 j1 * X j1 j) * Bs16 j p.2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, h2]

/-- **Fixed-point-freeness over `GF16`.** -/
theorem herm_fpf16 (X : Matrix (Fin 3) (Fin 3) GF16) (h : B16 * X * Bs16 = X) : X = 0 := by
  have hv : M16 *ᵥ (fun q => X q.1 q.2) = 0 := by
    funext p
    rw [M16_mulVec, h, sub_self]; rfl
  have : (fun q : Fin 3 × Fin 3 => X q.1 q.2) = 0 := by
    calc (fun q : Fin 3 × Fin 3 => X q.1 q.2) = (N16 * M16) *ᵥ (fun q => X q.1 q.2) := by
          rw [N16_mul_M16, Matrix.one_mulVec]
      _ = N16 *ᵥ (M16 *ᵥ (fun q => X q.1 q.2)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  ext i j
  exact congrFun this (i, j)

variable {K : Type} [Field K]

/-- **Fixed-point-freeness over any `K ≅ GF16`.** -/
theorem herm_fpf16_K (e : GF16 ≃+* K) {σ : K →+* K} (hσ4 : ∀ x, σ x = x ^ 4)
    (X : Matrix (Fin 3) (Fin 3) K) (h : B16K e * X * adjN σ (B16K e) = X) : X = 0 := by
  set f : GF16 →+* K := e.toRingHom
  set F := f.mapMatrix (m := Fin 3)
  have hBs : adjN σ (B16K e) = F Bs16 := by
    ext i j
    simp [adjN, B16K, Bs16, frob16, F, RingHom.mapMatrix_apply, hσ4]
    first | rfl | (ring_nf; rfl) | skip
  have hFinj : Function.Injective F := fun x y hxy => by
    ext i j
    have := congrFun (congrFun hxy i) j
    simpa [F, RingHom.mapMatrix_apply] using e.injective this
  set X' : Matrix (Fin 3) (Fin 3) GF16 := X.map e.symm
  have hXe : X = F X' := by
    ext i j; simp [X', F, RingHom.mapMatrix_apply]
    exact (e.apply_symm_apply _).symm
  have h' : B16 * X' * Bs16 = X' := by
    apply hFinj
    rw [map_mul, map_mul, ← hXe]
    rw [hBs] at h
    exact h
  have := herm_fpf16 X' h'
  rw [hXe, this, map_zero]

/-- the same for `B⁻¹` (the opposite radical) -/
theorem herm_fpf16_Ki (e : GF16 ≃+* K) {σ : K →+* K} (hσ4 : ∀ x, σ x = x ^ 4)
    (X : Matrix (Fin 3) (Fin 3) K) (h : B16iK e * X * adjN σ (B16iK e) = X) : X = 0 := by
  apply herm_fpf16_K e hσ4 X
  have h1 : B16K e * B16iK e = 1 := by
    have := congrArg (Matrix.map · e) B16_mul.1
    simpa [B16K, B16iK, ← Matrix.map_mul, Matrix.map_one] using this
  have h2 : adjN σ (B16iK e) * adjN σ (B16K e) = 1 := by
    rw [← adjN_mul, h1, adjN_one]
  calc B16K e * X * adjN σ (B16K e)
      = B16K e * (B16iK e * X * adjN σ (B16iK e)) * adjN σ (B16K e) := by rw [h]
    _ = (B16K e * B16iK e) * X * (adjN σ (B16iK e) * adjN σ (B16K e)) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [h1, h2]; simp

end CFSG.LeanEval.Ore.ExcResidue
