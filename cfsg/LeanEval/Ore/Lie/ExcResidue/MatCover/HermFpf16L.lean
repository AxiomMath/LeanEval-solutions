module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.HermFpf16

/-!
# `Herm₃` fixed-point-freeness, lower-radical form

`X ↦ B^* X B - X` has trivial kernel on `3 × 3` matrices over `GF16` (the lower Siegel radical
conjugated by `diag(B, B^{-*})`), certified by an explicit inverse `N16L` of its `9 × 9` matrix.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix CFSG.LeanEval.Ore.SUn

/-- the `9 × 9` matrix of `X ↦ B^* X B - X` -/
@[expose] def M16L : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) GF16 :=
  Matrix.of fun p q => Bs16 p.1 q.1 * B16 q.2 p.2 - (if p = q then 1 else 0)

@[expose] def N16Llist : List ℕ := [7, 6, 6, 6, 7, 1, 6, 1, 6, 6, 7, 1, 1, 6, 1, 6, 6, 6, 1, 6, 1, 1, 1, 0, 6, 6, 1, 6, 1, 6, 7, 6, 6, 1, 1, 6, 6, 6, 6, 6, 7, 1, 6, 1, 6, 6, 6, 1, 1, 6, 1, 6, 6, 6, 1, 1, 6, 6, 1, 6, 1, 0, 1, 6, 1, 6, 6, 6, 6, 1, 1, 6, 6, 6, 6, 6, 6, 1, 6, 1, 6]

@[expose] def N16L : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) GF16 :=
  Matrix.of fun p q => GF16.ofN (N16Llist.getD ((p.1.val * 3 + p.2.val) * 9 + (q.1.val * 3 + q.2.val)) 0)

set_option maxRecDepth 1000000 in
theorem N16L_mul_M16L : N16L * M16L = 1 := by
  unfold N16L M16L N16Llist Bs16 B16 frob16
  decide +kernel

theorem M16L_mulVec (X : Matrix (Fin 3) (Fin 3) GF16) (p : Fin 3 × Fin 3) :
    (M16L *ᵥ fun q => X q.1 q.2) p = (Bs16 * X * B16 - X) p.1 p.2 := by
  simp only [M16L, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, sub_mul,
    Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∑ x, ∑ y, (if p = (x, y) then (1 : GF16) else 0) * X x y = X p.1 p.2 := by
    obtain ⟨a, b⟩ := p
    simp [Prod.ext_iff, ite_and, Finset.sum_ite_eq]
  have h2 : ∑ x, ∑ y, Bs16 p.1 x * B16 y p.2 * X x y =
      ∑ j, (∑ j1, Bs16 p.1 j1 * X j1 j) * B16 j p.2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, h2]

theorem herm_fpf16L (X : Matrix (Fin 3) (Fin 3) GF16) (h : Bs16 * X * B16 = X) : X = 0 := by
  have hv : M16L *ᵥ (fun q => X q.1 q.2) = 0 := by
    funext p
    rw [M16L_mulVec, h, sub_self]; rfl
  have : (fun q : Fin 3 × Fin 3 => X q.1 q.2) = 0 := by
    calc (fun q : Fin 3 × Fin 3 => X q.1 q.2) = (N16L * M16L) *ᵥ (fun q => X q.1 q.2) := by
          rw [N16L_mul_M16L, Matrix.one_mulVec]
      _ = N16L *ᵥ (M16L *ᵥ (fun q => X q.1 q.2)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  ext i j
  exact congrFun this (i, j)

variable {K : Type} [Field K]

theorem herm_fpf16L_K (e : GF16 ≃+* K) {σ : K →+* K} (hσ4 : ∀ x, σ x = x ^ 4)
    (X : Matrix (Fin 3) (Fin 3) K) (h : adjN σ (B16K e) * X * B16K e = X) : X = 0 := by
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
  have h' : Bs16 * X' * B16 = X' := by
    apply hFinj
    rw [map_mul, map_mul, ← hXe]
    rw [hBs] at h
    exact h
  have := herm_fpf16L X' h'
  rw [hXe, this, map_zero]

/-- the same with `B⁻¹` -/
theorem herm_fpf16L_Ki (e : GF16 ≃+* K) {σ : K →+* K} (hσ4 : ∀ x, σ x = x ^ 4)
    (X : Matrix (Fin 3) (Fin 3) K) (h : adjN σ (B16iK e) * X * B16iK e = X) : X = 0 := by
  apply herm_fpf16L_K e hσ4 X
  have h1 : B16K e * B16iK e = 1 := by
    have := congrArg (Matrix.map · e) B16_mul.1
    simpa [B16K, B16iK, ← Matrix.map_mul, Matrix.map_one] using this
  have h2 : adjN σ (B16iK e) * adjN σ (B16K e) = 1 := by
    rw [← adjN_mul, h1, adjN_one]
  calc adjN σ (B16K e) * X * B16K e
      = adjN σ (B16K e) * (adjN σ (B16iK e) * X * B16iK e) * B16K e := by rw [h]
    _ = (adjN σ (B16K e) * adjN σ (B16iK e)) * X * (B16iK e * B16K e) := by
        simp only [Matrix.mul_assoc]
    _ = X := by
        have h3 : B16iK e * B16K e = 1 := by
          have := congrArg (Matrix.map · e) B16_mul.2
          simpa [B16K, B16iK, ← Matrix.map_mul, Matrix.map_one] using this
        have h4 : adjN σ (B16K e) * adjN σ (B16iK e) = 1 := by
          rw [← adjN_mul, h3, adjN_one]
        rw [h3, h4]; simp

end CFSG.LeanEval.Ore.ExcResidue
