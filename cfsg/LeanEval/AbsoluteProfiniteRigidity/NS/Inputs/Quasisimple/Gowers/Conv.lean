module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Gowers.Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# Gowers.Conv

Convolution operators `T_f v = f * v` on `EuclideanSpace ℂ G`, right translations and their
adjoints; the operator-theoretic input for Gowers' trick (Nikolov–Segal, Annals 2007, §2).
-/

public section

namespace NikolovSegal.KeyThm.Gowers

open Module

variable {G : Type*} [Group G] [Fintype G]

/-- `T_f v = f * v`, `(T_f v) x = ∑ z, f (x z⁻¹) v z`. -/
@[expose] noncomputable def convOp (f : G → ℂ) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G :=
  letI := Classical.decEq G
  Matrix.toEuclideanLin (Matrix.of fun x z : G => f (x * z⁻¹))

theorem convOp_apply (f : G → ℂ) (v : EuclideanSpace ℂ G) (x : G) :
    (convOp f v).ofLp x = ∑ z, f (x * z⁻¹) * v z := by
  classical
  simp [convOp, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Right translation `(R h v) z = v (z h)`. -/
@[expose] noncomputable def rightTrans (h : G) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G :=
  (WithLp.linearEquiv 2 ℂ (G → ℂ)).symm ∘ₗ (LinearMap.funLeft ℂ ℂ (fun z : G => z * h)) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (G → ℂ))

@[simp] theorem rightTrans_apply (h : G) (v : EuclideanSpace ℂ G) (z : G) :
    (rightTrans h v).ofLp z = v.ofLp (z * h) := by
  simp [rightTrans, LinearMap.funLeft]

@[expose] noncomputable def rightRep : G →* Module.End ℂ (EuclideanSpace ℂ G) where
  toFun := rightTrans
  map_one' := by ext v z; simp [rightTrans_apply]
  map_mul' := by intro g h; ext v z; simp [rightTrans_apply, mul_assoc]

theorem convOp_rightTrans (f : G → ℂ) (h : G) (v : EuclideanSpace ℂ G) :
    convOp f (rightTrans h v) = rightTrans h (convOp f v) := by
  ext x
  rw [rightTrans_apply, convOp_apply, convOp_apply]
  simp only [rightTrans_apply]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun z => ?_
  simp [mul_inv_rev, mul_assoc]

theorem inner_rightTrans (h : G) (u w : EuclideanSpace ℂ G) :
    inner ℂ (rightTrans h u) w = inner ℂ u (rightTrans h⁻¹ w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, rightTrans_apply]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun z => ?_
  simp

theorem adjoint_convOp_rightTrans (f : G → ℂ) (h : G) (u : EuclideanSpace ℂ G) :
    LinearMap.adjoint (convOp f) (rightTrans h u) = rightTrans h (LinearMap.adjoint (convOp f) u) :=
      by
  apply ext_inner_right ℂ
  intro w
  rw [LinearMap.adjoint_inner_left, inner_rightTrans, inner_rightTrans,
    LinearMap.adjoint_inner_left,
    convOp_rightTrans]

theorem norm_sq_eq_sum (v : EuclideanSpace ℂ G) : ‖v‖ ^ 2 = ∑ z, ‖v.ofLp z‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

theorem norm_convOp_basis (f : G → ℂ) (z : G) :
    ‖convOp f (EuclideanSpace.basisFun G ℂ z)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  classical
  rw [norm_sq_eq_sum]
  simp only [convOp_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Fintype.sum_equiv (Equiv.mulRight z⁻¹) _ _ fun x => by simp

theorem trace_adjoint_convOp (f : G → ℂ) :
    RCLike.re (LinearMap.trace ℂ _ (LinearMap.adjoint (convOp f) ∘ₗ convOp f)) =
      Fintype.card G * ∑ z, ‖f z‖ ^ 2 := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun G ℂ)]
  have : ∀ z, inner ℂ ((EuclideanSpace.basisFun G ℂ) z)
      ((LinearMap.adjoint (convOp f) ∘ₗ convOp f) ((EuclideanSpace.basisFun G ℂ) z)) =
      ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ← norm_convOp_basis f z]
    push_cast
    rfl
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  exact RCLike.ofReal_re_ax _

theorem rightRep_apply (h : G) (v : EuclideanSpace ℂ G) : rightRep h v = rightTrans h v := rfl

theorem re_inner_adjoint_convOp (f : G → ℂ) (v : EuclideanSpace ℂ G) :
    RCLike.re (inner ℂ ((LinearMap.adjoint (convOp f) ∘ₗ convOp f) v) v) = ‖convOp f v‖ ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow]
  exact RCLike.ofReal_re_ax _

theorem convOp_eq_zero_of_fixed (f : G → ℂ) (hf : ∑ z, f z = 0) (v : EuclideanSpace ℂ G)
    (hv : ∀ h, rightTrans h v = v) : convOp f v = 0 := by
  ext x
  have hc : ∀ z, v.ofLp z = v.ofLp 1 := fun z => by
    have := congrArg (fun u : EuclideanSpace ℂ G => u.ofLp 1) (hv z)
    simpa using this
  rw [convOp_apply]
  simp only [hc, ← Finset.sum_mul]
  have : ∑ z, f (x * z⁻¹) = 0 := by
    rw [← hf]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun z => by simp
  simp [this]

theorem conv_l2_bound (m : ℕ) (hq : IsQuasirandom G m) (f : G → ℂ) (hf : ∑ z, f z = 0)
    (v : EuclideanSpace ℂ G) :
    (m : ℝ) * ‖convOp f v‖ ^ 2 ≤ Fintype.card G * (∑ z, ‖f z‖ ^ 2) * ‖v‖ ^ 2 := by
  classical
  have key := spectral_bound m hq (rightRep (G := G)) (LinearMap.adjoint (convOp f) ∘ₗ convOp f)
    (LinearMap.isSymmetric_adjoint_mul_self (convOp f))
    (fun v => by rw [re_inner_adjoint_convOp]; positivity)
    (fun h v => by
      simp only [LinearMap.comp_apply, rightRep_apply]
      rw [convOp_rightTrans, adjoint_convOp_rightTrans])
    (fun v hv => by
      simp only [rightRep_apply] at hv
      simp [convOp_eq_zero_of_fixed f hf v hv])
    (by rw [trace_adjoint_convOp]; positivity) v
  rw [trace_adjoint_convOp, re_inner_adjoint_convOp] at key
  exact key

end NikolovSegal.KeyThm.Gowers
