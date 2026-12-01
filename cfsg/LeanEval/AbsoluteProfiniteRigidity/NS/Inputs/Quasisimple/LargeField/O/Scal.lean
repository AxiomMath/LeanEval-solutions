module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Levi

/-!
# Scalar torus elements `dscal λ = diag(λ, 1, λ⁻¹)` (node `om_lf_scal`)

`levGL` multiplies blockwise; `dscal λ ∈ OG`; `dscal (κ²) ∈ OmG` as the commutator `[dscal κ, w]`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om
open scoped commutatorElement

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem levGL_mul (a b a' b' : Fin m → Kˣ) (H H' : GL κ K) :
    levGL a b H * levGL a' b' H' = levGL (fun j => a j * a' j) (fun j => b j * b' j) (H * H') := by
  apply Units.ext
  simp only [Units.val_mul, levGL_val, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.diagonal_mul_diagonal, Units.val_mul]

/-- . -/
@[expose] def dscal (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (lam : Kˣ) : GL (OI m κ) K :=
  levGL (fun _ => lam) (fun _ => lam⁻¹) 1

theorem dscal_mul (lam mu : Kˣ) : dscal m κ (K := K) lam * dscal m κ mu = dscal m κ (lam * mu) := by
  unfold dscal
  rw [levGL_mul]
  congr 1
  · funext j; simp [mul_comm]
  · exact one_mul 1

theorem levGL_mulVec (a b : Fin m → Kˣ) (H : GL κ K) (v : OI m κ → K) :
    ((levGL a b H : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
      omp_ins (fun i => (a i : K) * vx v i) ((H : Matrix κ κ K) *ᵥ vz v) (fun i => (b i : K) * vy v i) := by
  funext r
  rcases r with (i | k) | j
  · simp [levGL_val, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks, Matrix.diagonal_apply]
  · simp [levGL_val, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks, Matrix.diagonal_apply]
  · simp [levGL_val, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks, Matrix.diagonal_apply]

theorem dscal_mem_OG (M₀ : Matrix κ κ K) (lam : Kˣ) : dscal m κ lam ∈ OG m M₀ := by
  intro v
  change Qf M₀ (((dscal m κ lam : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = Qf M₀ v
  rw [dscal, levGL_mulVec, om_Qf_ins]
  simp only [Qf, Matrix.one_mulVec, Units.val_one]
  congr 1
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (lam : K) * ((lam⁻¹ : Kˣ) : K) = 1 := by simp
  calc (lam : K) * vx v i * (((lam⁻¹ : Kˣ) : K) * vy v i) = ((lam : K) * ((lam⁻¹ : Kˣ) : K)) * (vx v i * vy v i) := by ring
    _ = vx v i * vy v i := by rw [this, one_mul]

theorem dscal_one : dscal m κ (K := K) 1 = 1 := by
  apply Units.ext
  simp [dscal, levGL_val, Matrix.fromBlocks_one]

theorem dscal_inv (lam : Kˣ) : (dscal m κ (K := K) lam)⁻¹ = dscal m κ lam⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, dscal_mul, mul_inv_cancel, dscal_one]

theorem wG_conj_dscal (lam : Kˣ) :
    wG m κ K * dscal m κ lam * (wG m κ K)⁻¹ = dscal m κ lam⁻¹ := by
  unfold dscal
  rw [wG_conj_lev]
  simp

theorem dscal_sq_mem_OmG (M₀ : Matrix κ κ K) (lam : Kˣ) : dscal m κ (lam ^ 2) ∈ OmG m M₀ := by
  have h : ⁅dscal m κ (K := K) lam, wG m κ K⁆ = dscal m κ (lam ^ 2) := by
    rw [commutatorElement_def]
    have h1 : wG m κ K * (dscal m κ (K := K) lam)⁻¹ * (wG m κ K)⁻¹ = dscal m κ lam := by
      rw [dscal_inv, wG_conj_dscal, inv_inv]
    calc dscal m κ (K := K) lam * wG m κ K * (dscal m κ lam)⁻¹ * (wG m κ K)⁻¹
        = dscal m κ lam * (wG m κ K * (dscal m κ lam)⁻¹ * (wG m κ K)⁻¹) := by simp only [mul_assoc]
      _ = dscal m κ (lam ^ 2) := by rw [h1, dscal_mul, sq]
  rw [← h]
  exact Subgroup.commutator_mem_commutator (dscal_mem_OG M₀ lam) (wG_mem_OG M₀)

end NikolovSegal.Quasisimple.LargeField.O
