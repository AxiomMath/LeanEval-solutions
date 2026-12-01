module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSim

/-!
# The plane part of the standard Levi element is monomial (plus type) (node `om_lf_spinplus`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K]

theorem levGL_mulVec_Z (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (k : Fin 2) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ
        (Pi.single (.inl (.inr k)) (1 : K)) =
      fun r => match r with
        | .inl (.inl _) => 0
        | .inl (.inr j) => (H : Matrix (Fin 2) (Fin 2) K) j k
        | .inr _ => 0 := by
  funext r
  rw [Matrix.mulVec_single_one]
  rcases r with (i | j) | i <;> simp [levGL_val, Matrix.fromBlocks_apply₁₁]

theorem plus_H_mono (m : ℕ) (σ : K ≃+* K) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (ν : K)
    (hsim : ∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K)
      (((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ
        (fun i => σ (w i))) = ν * σ (Qf (obr_M₀plus K) w)) :
    ((H : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧ (H : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) ∨
    ((H : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 ∧ (H : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) := by
  have key : ∀ k : Fin 2, (H : Matrix (Fin 2) (Fin 2) K) 0 k * (H : Matrix (Fin 2) (Fin 2) K) 1 k = 0 := by
    intro k
    have h := hsim (Pi.single (.inl (.inr k)) 1)
    have hσ : (fun i => σ ((Pi.single (.inl (.inr k)) (1 : K) : OI m (Fin 2) → K) i)) =
        Pi.single (.inl (.inr k)) 1 := by
      funext r; by_cases hr : r = .inl (.inr k) <;> simp [Pi.single_apply, hr]
    rw [hσ, levGL_mulVec_Z] at h
    fin_cases k <;>
      simpa [Qf, vx, vy, vz, dotProduct, Matrix.mulVec, Fin.sum_univ_two, obr_M₀plus,
        Pi.single_apply] using h
  have k0 := key 0
  have k1 := key 1
  have hdet : (H : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := (H.isUnit.map (Matrix.detMonoidHom)).ne_zero
  rw [Matrix.det_fin_two] at hdet
  by_cases h10 : (H : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · left
    refine ⟨?_, h10⟩
    have h00 : (H : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
      intro h; apply hdet; simp [h, h10]
    have h11 : (H : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
      intro h; apply hdet; simp [h, h10]
    exact (mul_eq_zero.1 k1).resolve_right h11
  · right
    have h00 : (H : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := (mul_eq_zero.1 k0).resolve_right h10
    refine ⟨h00, ?_⟩
    have h01 : (H : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 := by
      intro h; apply hdet; simp [h, h00]
    exact (mul_eq_zero.1 k1).resolve_left h01

end NikolovSegal.Quasisimple.LargeField.O
