module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover3GL16Core

/-!
# The `GL₃(16)` cover over an arbitrary field with 16 elements

Transport of `gl3_cover16` along a ring isomorphism `e : GF16 ≃+* K`.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix

variable {K : Type} [Field K]

/-- the source `B` transported to `K` -/
@[expose] def B16K (e : GF16 ≃+* K) : Matrix (Fin 3) (Fin 3) K := B16.map e
/-- its inverse -/
@[expose] def B16iK (e : GF16 ≃+* K) : Matrix (Fin 3) (Fin 3) K := B16i.map e

theorem gl3_cover16_K (e : GF16 ≃+* K) (A : Matrix.SpecialLinearGroup (Fin 3) K)
    (h1 : (A : Matrix (Fin 3) (Fin 3) K) ≠ e (GF16.ofN 6) • 1)
    (h2 : (A : Matrix (Fin 3) (Fin 3) K) ≠ e (GF16.ofN 7) • 1)
    (h3 : ((A : Matrix (Fin 3) (Fin 3) K) - 1) * ((A : Matrix (Fin 3) (Fin 3) K) - 1) = 0 →
      (A : Matrix (Fin 3) (Fin 3) K) = 1) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 3) K,
      (A : Matrix (Fin 3) (Fin 3) K) =
        (P : Matrix (Fin 3) (Fin 3) K) * B16K e * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) :
          Matrix (Fin 3) (Fin 3) K) *
        ((Q : Matrix (Fin 3) (Fin 3) K) * B16iK e *
          ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) := by
  set f : GF16 →+* K := e.toRingHom with hf
  set F := f.mapMatrix (m := Fin 3) with hF
  have hFinj : Function.Injective F := fun x y h => by
    ext i j
    have := congrFun (congrFun h i) j
    simpa [hF, RingHom.mapMatrix_apply] using e.injective this
  have hFsmul : ∀ c : GF16, F (c • (1 : Matrix (Fin 3) (Fin 3) GF16)) = e c • 1 := fun c => by
    ext i j; by_cases hij : i = j <;> simp [hF, RingHom.mapMatrix_apply, Matrix.one_apply, hij] <;> first | rfl | skip
  set A' : Matrix.SpecialLinearGroup (Fin 3) GF16 := Matrix.SpecialLinearGroup.map e.symm.toRingHom A
    with hA'
  have hAe : (A : Matrix (Fin 3) (Fin 3) K) = F (A' : Matrix (Fin 3) (Fin 3) GF16) := by
    ext i j; simp [hA', hF, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
    exact (e.apply_symm_apply _).symm
  obtain ⟨P, Q, hPQ⟩ := gl3_cover16 A'
    (fun h => h1 (by rw [hAe, h, hFsmul]))
    (fun h => h2 (by rw [hAe, h, hFsmul]))
    (fun h => by
      apply hFinj
      have := h3 (by
        rw [hAe, ← map_one F, ← map_sub, ← map_mul, h, map_zero])
      rw [← hAe, this, map_one])
  refine ⟨Matrix.SpecialLinearGroup.map f P, Matrix.SpecialLinearGroup.map f Q, ?_⟩
  have hPi : (((Matrix.SpecialLinearGroup.map f P)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) = F ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) GF16) :
        Matrix (Fin 3) (Fin 3) GF16) := by
    rw [← map_inv]; rfl
  have hQi : (((Matrix.SpecialLinearGroup.map f Q)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) = F ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin 3) GF16) :
        Matrix (Fin 3) (Fin 3) GF16) := by
    rw [← map_inv]; rfl
  rw [hAe, hPQ, hPi, hQi]
  simp only [map_mul]
  rfl

end CFSG.LeanEval.Ore.ExcResidue
