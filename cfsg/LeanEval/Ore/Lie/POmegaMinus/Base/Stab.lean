module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Trans

/-!
# B2: the pointwise stabiliser of the hyperbolic pair `(e0,f0)` in the isometry group.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

/-- vectors `u1` (`w = 1`) and `u2` (`w = -t`) spanning the anisotropic plane. -/
@[expose] def u1 : Idx 1 → K := Pi.single (.inr (.inr 0)) 1
@[expose] def u2 : Idx 1 → K := Pi.single (.inr (.inr 1)) 1

theorem decomp (v : Idx 1 → K) :
    v = v (.inl 0) • e0 + v (.inr (.inl 0)) • f0 + v (.inr (.inr 0)) • u1 + v (.inr (.inr 1)) • u2 := by
  ext i
  rcases i with ⟨i⟩ | ⟨i⟩ | ⟨i⟩
  · fin_cases i; simp [e0, f0, u1, u2, Pi.single_apply]
  · fin_cases i; simp [e0, f0, u1, u2, Pi.single_apply]
  · fin_cases i <;> simp [e0, f0, u1, u2, Pi.single_apply]

theorem Bf_f0 (w : Idx 1 → K) : Bf b c (f0 : Idx 1 → K) w = w (.inl 0) := by
  simp [Bf, f0, Pi.single_apply]

section
variable (g : Matrix (Idx 1) (Idx 1) K) (hg : ∀ v, Q 1 K b c (g *ᵥ v) = Q 1 K b c v)
include hg

theorem Bf_mulVec (v w : Idx 1 → K) : Bf b c (g *ᵥ v) (g *ᵥ w) = Bf b c v w := by
  have h1 := Q_add (b := b) (c := c) (m := 1) v w
  have h2 := Q_add (b := b) (c := c) (m := 1) (g *ᵥ v) (g *ᵥ w)
  simp only [← Matrix.mulVec_add, hg] at h2
  linear_combination h1 - h2

end

@[expose] noncomputable def Wv (v : Idx 1 → K) : F b c := wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)))

theorem Wv_add (v w : Idx 1 → K) : Wv b c (v + w) = Wv b c v + Wv b c w := by
  simp [Wv, wv]; ring

theorem Wv_smul (a : K) (v : Idx 1 → K) : Wv b c (a • v) = algebraMap K (F b c) a * Wv b c v := by
  simp [Wv, wv]; ring

theorem Wv_u1 : Wv b c (u1 : Idx 1 → K) = 1 := by simp [Wv, wv, u1, Pi.single_apply]
theorem Wv_u2 : Wv b c (u2 : Idx 1 → K) = -rt b c := by simp [Wv, wv, u2, Pi.single_apply]
theorem Wv_e0 : Wv b c (e0 : Idx 1 → K) = 0 := by simp [Wv, wv, e0, Pi.single_apply]
theorem Wv_f0 : Wv b c (f0 : Idx 1 → K) = 0 := by simp [Wv, wv, f0, Pi.single_apply]

theorem Wv_decomp (v : Idx 1 → K) : Wv b c v = algebraMap K (F b c) (v (.inr (.inr 0))) -
    algebraMap K (F b c) (v (.inr (.inr 1))) * rt b c := rfl

theorem algQ' (v : Idx 1 → K) : algebraMap K (F b c) (Q 1 K b c v) =
    algebraMap K _ (v (.inl 0)) * algebraMap K _ (v (.inr (.inl 0))) + Wv b c v * sg b c (Wv b c v) :=
  algQ b c v

theorem Q_u1 : Q 1 K b c (u1 : Idx 1 → K) = 1 := by simp [Q, CFSG.MatrixModel.minusQuadCore, u1, Pi.single_apply]
theorem Q_u2 : Q 1 K b c (u2 : Idx 1 → K) = c := by simp [Q, CFSG.MatrixModel.minusQuadCore, u2, Pi.single_apply]
theorem Q_u12 : Q 1 K b c ((u1 + u2 : Idx 1 → K)) = 1 + b + c := by
  simp [Q, CFSG.MatrixModel.minusQuadCore, u1, u2, Pi.single_apply]

theorem Phi_eq (v : Idx 1 → K) : Phi b c v =
    !![algebraMap K (F b c) (v (.inl 0)), Wv b c v; sg b c (Wv b c v), -algebraMap K (F b c) (v (.inr (.inl 0)))] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Phi, Wv]

/-- the diagonal matrix `diag(θ,1)`. -/
@[expose] noncomputable def Dg (θ : F b c) : Matrix (Fin 2) (Fin 2) (F b c) := !![θ, 0; 0, 1]

section
variable (g : Matrix (Idx 1) (Idx 1) K) (hg : ∀ v, Q 1 K b c (g *ᵥ v) = Q 1 K b c v)
  (hge : g *ᵥ e0 = e0) (hgf : g *ᵥ f0 = f0)
include hg hge hgf

theorem coord_x (w : Idx 1 → K) : (g *ᵥ w) (.inl 0) = w (.inl 0) := by
  have := Bf_mulVec b c g hg f0 w
  rw [hgf, Bf_f0, Bf_f0] at this; exact this

theorem coord_y (w : Idx 1 → K) : (g *ᵥ w) (.inr (.inl 0)) = w (.inr (.inl 0)) := by
  have := Bf_mulVec b c g hg e0 w
  rw [hge, Bf_e0, Bf_e0] at this; exact this

theorem Wv_g (v : Idx 1 → K) : Wv b c (g *ᵥ v) = algebraMap K (F b c) (v (.inr (.inr 0))) * Wv b c (g *ᵥ u1) +
    algebraMap K (F b c) (v (.inr (.inr 1))) * Wv b c (g *ᵥ u2) := by
  conv_lhs => rw [decomp v]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Wv_add, Wv_smul, hge, hgf, Wv_e0, Wv_f0]
  ring

theorem norm_theta : Wv b c (g *ᵥ u1) * sg b c (Wv b c (g *ᵥ u1)) = 1 := by
  have h := algQ' b c (g *ᵥ u1)
  rw [hg, Q_u1, coord_x b c g hg hge hgf, coord_y b c g hg hge hgf] at h
  simpa [u1, Pi.single_apply] using h.symm

theorem norm_kappa : Wv b c (g *ᵥ u2) * sg b c (Wv b c (g *ᵥ u2)) = algebraMap K (F b c) c := by
  have h := algQ' b c (g *ᵥ u2)
  rw [hg, Q_u2, coord_x b c g hg hge hgf, coord_y b c g hg hge hgf] at h
  simpa [u2, Pi.single_apply] using h.symm

theorem norm_sum : (Wv b c (g *ᵥ u1) + Wv b c (g *ᵥ u2)) * sg b c (Wv b c (g *ᵥ u1) + Wv b c (g *ᵥ u2)) =
    1 + algebraMap K (F b c) b + algebraMap K (F b c) c := by
  have h := algQ' b c (g *ᵥ (u1 + u2))
  rw [hg, Q_u12, coord_x b c g hg hge hgf, coord_y b c g hg hge hgf, Matrix.mulVec_add, Wv_add] at h
  simpa [u1, u2, Pi.single_apply] using h.symm

theorem stab_form : ∃ θ : F b c, θ * sg b c θ = 1 ∧
    ((∀ v, Phi b c (g *ᵥ v) = Dg b c θ * Phi b c v * ct b c (Dg b c θ)) ∨
     (∀ v, Phi b c (g *ᵥ v) = Dg b c θ * (Phi b c v)ᵀ * ct b c (Dg b c θ))) := by
  set θ := Wv b c (g *ᵥ u1) with hθdef
  set κ := Wv b c (g *ᵥ u2) with hκdef
  have hθ : θ * sg b c θ = 1 := norm_theta b c g hg hge hgf
  have hκ : κ * sg b c κ = algebraMap K (F b c) c := norm_kappa b c g hg hge hgf
  have hs := norm_sum b c g hg hge hgf
  simp only [map_add] at hs
  have hcross : θ * sg b c κ + κ * sg b c θ = algebraMap K (F b c) b := by
    linear_combination hs - hθ - hκ
  set ψ := κ * sg b c θ with hψ
  have hψ1 : ψ * sg b c ψ = algebraMap K (F b c) c := by
    simp only [hψ, map_mul, sg_sg]
    linear_combination (sg b c θ * θ) * hκ + algebraMap K (F b c) c * hθ
  have hψ2 : ψ + sg b c ψ = algebraMap K (F b c) b := by
    simp only [hψ, map_mul, sg_sg]; linear_combination hcross
  have hprod : (-rt b c - ψ) * (-rt b c - sg b c ψ) = 0 := by
    linear_combination rt_aeval b c + rt b c * hψ2 + hψ1
  have hκψ : κ = ψ * θ := by
    simp only [hψ]; linear_combination (-κ) * hθ + 0 * hψ1
  have hWg := Wv_g b c g hg hge hgf
  have hX := coord_x b c g hg hge hgf
  have hY := coord_y b c g hg hge hgf
  refine ⟨θ, hθ, ?_⟩
  rcases mul_eq_zero.1 hprod with h | h
  · have hk : κ = θ * (-rt b c) := by
      have : ψ = -rt b c := by linear_combination -h
      rw [hκψ, this]; ring
    left
    intro v
    have hW' : Wv b c (g *ᵥ v) = θ * Wv b c v := by
      rw [hWg v, ← hθdef, ← hκdef, hk, Wv_decomp b c v]; ring
    rw [Phi_eq b c (g *ᵥ v), hW', hX, hY, Phi_eq b c v]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dg, ct, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(AdjoinRoot.of (fp b c) (v (.inl 0)))) * hθ
    · ring
  · have hk : κ = θ * (-(sg b c (rt b c))) := by
      have h2 : sg b c ψ = -rt b c := by linear_combination -h
      have : ψ = -sg b c (rt b c) := by
        have := congrArg (sg b c) h2
        rw [sg_sg, map_neg] at this; exact this
      rw [hκψ, this]; ring
    right
    intro v
    have hW' : Wv b c (g *ᵥ v) = θ * sg b c (Wv b c v) := by
      rw [hWg v, ← hθdef, ← hκdef, hk, Wv_decomp b c v]
      simp only [map_sub, map_mul, sg_alg]; ring
    rw [Phi_eq b c (g *ᵥ v), hW', hX, hY, Phi_eq b c v]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dg, ct, Matrix.mul_apply, Fin.sum_univ_two, sg_sg, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    · linear_combination (-(AdjoinRoot.of (fp b c) (v (.inl 0)))) * hθ
    all_goals ring

end

end CFSG.LeanEval.Ore.OmegaMinus.Base
