module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.OmRp

/-! # The swap `X ↔ Y` of the orthogonal model and the opposite radical `Rm` -/

@[expose] public section

namespace NikolovSegal.TwoGen.OmBdd

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Swap of the `X` and `Y` coordinates. -/
def swF : OI m κ → OI m κ
  | .inl (.inl i) => .inr i
  | .inl (.inr k) => .inl (.inr k)
  | .inr i => .inl (.inl i)

theorem swF_swF (r : OI m κ) : swF (swF r) = r := by
  rcases r with (i | k) | i <;> rfl

theorem swF_inj : Function.Injective (swF : OI m κ → OI m κ) :=
  fun a b h => by rw [← swF_swF a, h, swF_swF]

theorem rkd_swF (r : OI m κ) : rkd (swF r) = rk r := by
  rcases r with (i | k) | i <;> rfl

theorem rk_swF (r : OI m κ) : rk (swF r) = rkd r := by
  rcases r with (i | k) | i <;> rfl

/-- The permutation matrix of `swF`. -/
def swM (K : Type) [Field K] (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Matrix (OI m κ) (OI m κ) K := Matrix.of fun i j => if swF i = j then 1 else 0

theorem swM_mul_apply (M : Matrix (OI m κ) (OI m κ) K) (i j : OI m κ) :
    (swM K m κ * M) i j = M (swF i) j := by
  simp [swM, Matrix.mul_apply]

theorem mul_swM_apply (M : Matrix (OI m κ) (OI m κ) K) (i j : OI m κ) :
    (M * swM K m κ) i j = M i (swF j) := by
  simp only [swM, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (swF j)]
  · simp [swF_swF]
  · intro b _ hb
    have : ¬ swF b = j := fun h => hb (by rw [← h, swF_swF])
    simp [this]
  · simp

theorem swM_mul_swM : swM K m κ * swM K m κ = 1 := by
  ext i j
  rw [swM_mul_apply]
  simp [swM, Matrix.one_apply, swF_swF]

/-- The swap as an element of `GL`. -/
def sGL (K : Type) [Field K] (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] : GL (OI m κ) K :=
  ⟨swM K m κ, swM K m κ, swM_mul_swM, swM_mul_swM⟩

theorem sGL_conj_apply (g : GL (OI m κ) K) (i j : OI m κ) :
    ((sGL K m κ * g * sGL K m κ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j =
      (g : Matrix (OI m κ) (OI m κ) K) (swF i) (swF j) := by
  show (swM K m κ * (g : Matrix (OI m κ) (OI m κ) K) * swM K m κ) i j = _
  rw [mul_swM_apply, swM_mul_apply]

theorem swM_mulVec (v : OI m κ → K) (r : OI m κ) : (swM K m κ *ᵥ v) r = v (swF r) := by
  simp [swM, Matrix.mulVec, dotProduct]

theorem sGL_mem_OG (M₀ : Matrix κ κ K) : sGL K m κ ∈ OG m M₀ := by
  intro v
  have hx : vx (swM K m κ *ᵥ v) = vy v := funext fun i => swM_mulVec v _
  have hy : vy (swM K m κ *ᵥ v) = vx v := funext fun i => swM_mulVec v _
  have hz : vz (swM K m κ *ᵥ v) = vz v := funext fun i => swM_mulVec v _
  show Qf M₀ (swM K m κ *ᵥ v) = Qf M₀ v
  simp only [Qf, hx, hy, hz]
  rw [dotProduct_comm]

theorem sGL_inv : (sGL K m κ)⁻¹ = sGL K m κ :=
  inv_eq_of_mul_eq_one_right (Units.ext swM_mul_swM)

theorem sGL_conj_mem_OG (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ OG m M₀) :
    sGL K m κ * g * sGL K m κ ∈ OG m M₀ :=
  (OG m M₀).mul_mem ((OG m M₀).mul_mem (sGL_mem_OG M₀) hg) (sGL_mem_OG M₀)

theorem sGL_conj_Rm (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ Rm m M₀) :
    sGL K m κ * g * sGL K m κ ∈ Rp m M₀ := by
  refine ⟨sGL_conj_mem_OG M₀ hg.1, fun i j hij => ?_⟩
  rw [sGL_conj_apply]
  have := hg.2 (swF i) (swF j) (by rw [rkd_swF, rkd_swF]; exact hij)
  rw [this]
  simp [Matrix.one_apply, swF_inj.eq_iff]

theorem sGL_conj_Rp (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ Rp m M₀) :
    sGL K m κ * g * sGL K m κ ∈ Rm m M₀ := by
  refine ⟨sGL_conj_mem_OG M₀ hg.1, fun i j hij => ?_⟩
  rw [sGL_conj_apply]
  have := hg.2 (swF i) (swF j) (by rw [rk_swF, rk_swF]; exact hij)
  rw [this]
  simp [Matrix.one_apply, swF_inj.eq_iff]

theorem sGL_conj_dMat (a : GL (Fin m) K) :
    sGL K m κ * dMat m κ a * sGL K m κ = dMat m κ (glT (a⁻¹)) := by
  apply Units.ext
  ext i j
  rw [sGL_conj_apply]
  rcases i with (i | k) | i <;> rcases j with (j | l) | j <;>
    simp [dMat_val, glT, swF, Matrix.fromBlocks, Matrix.one_apply]

end NikolovSegal.TwoGen.OmBdd
