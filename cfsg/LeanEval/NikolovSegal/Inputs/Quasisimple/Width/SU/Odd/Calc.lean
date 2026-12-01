module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Model

/-!
# Group law of the odd Siegel parabolic (node `wSU-odd-calc`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rho_mat (hσ : IsUnitaryInvolution σ) (v : ι → F) (S : Matrix ι ι F) (h) :
    UHo.mat (rho σ hσ v S h) = blk3 1 v S 0 1 (fun i => - σ (v i)) 0 0 1 := rfl

theorem lam_mat (hσ : IsUnitaryInvolution σ) (y : ι → F) (T : Matrix ι ι F) (h) :
    UHo.mat (lam σ hσ y T h) = blk3 1 0 0 y 1 0 T (fun i => - σ (y i)) 1 := rfl

theorem leviO_mat (hσ : IsUnitaryInvolution σ) (a : GL ι F) :
    UHo.mat (leviO σ hσ a) = leviOMat σ a := rfl

theorem cj_vecMulVec (hσ : IsUnitaryInvolution σ) (u w : ι → F) :
    cj σ (vecMulVec u w) = vecMulVec (fun i => σ (w i)) (fun i => σ (u i)) := by
  ext x y; simp [vecMulVec_apply, mul_comm]

/-- The constraint for the product. -/
theorem rho_cond_mul (hσ : IsUnitaryInvolution σ) {v v' : ι → F} {S S' : Matrix ι ι F}
    (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0)
    (h' : S' + cj σ S' + vecMulVec v' (fun i => σ (v' i)) = 0) :
    (S + S' - vecMulVec v (fun i => σ (v' i))) + cj σ (S + S' - vecMulVec v (fun i => σ (v' i))) +
      vecMulVec (v + v') (fun i => σ ((v + v') i)) = 0 := by
  ext x y
  have e1 := congrFun (congrFun h x) y
  have e2 := congrFun (congrFun h' x) y
  simp [vecMulVec_apply, cj, hσ.invol] at e1 e2 ⊢
  linear_combination e1 + e2

theorem rho_mul (hσ : IsUnitaryInvolution σ) (v v' : ι → F) (S S' : Matrix ι ι F) (h h') :
    rho σ hσ v S h * rho σ hσ v' S' h' =
      rho σ hσ (v + v') (S + S' - vecMulVec v (fun i => σ (v' i))) (rho_cond_mul hσ h h') := by
  apply UHo.ext_mat
  rw [UHo.mat_mul, rho_mat, rho_mat, rho_mat, blk3_mul]
  congr 1
  blk_close


theorem cj_mulVec_vecMulVec (hσ : IsUnitaryInvolution σ) (A : Matrix ι ι F) (u w : ι → F) :
    vecMulVec (A *ᵥ u) (fun i => σ ((A *ᵥ w) i)) = A * vecMulVec u (fun i => σ (w i)) * cj σ A := by
  ext x y
  simp [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, cj, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_comm, mul_left_comm, mul_assoc]

theorem rho_cond_conj (hσ : IsUnitaryInvolution σ) (a : Matrix ι ι F) (d : F) (hd : σ d * d = 1)
    {v : ι → F} {S : Matrix ι ι F} (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) :
    a * S * cj σ a + cj σ (a * S * cj σ a) +
      vecMulVec (d⁻¹ • (a *ᵥ v)) (fun i => σ ((d⁻¹ • (a *ᵥ v)) i)) = 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have e1 : cj σ (a * S * cj σ a) = a * cj σ S * cj σ a := by
    rw [cj_mul, cj_mul, cj_cj hσ.invol, Matrix.mul_assoc]
  have e2 : vecMulVec (d⁻¹ • (a *ᵥ v)) (fun i => σ ((d⁻¹ • (a *ᵥ v)) i)) =
      a * vecMulVec v (fun i => σ (v i)) * cj σ a := by
    have hn : d⁻¹ * σ d⁻¹ = 1 := by
      rw [map_inv₀, ← mul_inv, mul_comm, hd, inv_one]
    rw [← cj_mulVec_vecMulVec hσ]
    ext x y
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination ((a *ᵥ v) x * σ ((a *ᵥ v) y)) * hn
  rw [e1, e2]
  calc a * S * cj σ a + a * cj σ S * cj σ a + a * vecMulVec v (fun i => σ (v i)) * cj σ a
      = a * (S + cj σ S + vecMulVec v (fun i => σ (v i))) * cj σ a := by
        simp only [Matrix.mul_add, Matrix.add_mul]
    _ = 0 := by rw [h]; simp

theorem leviO_mul_rho (hσ : IsUnitaryInvolution σ) (a : GL ι F) (v : ι → F) (S : Matrix ι ι F) (h) :
    leviO σ hσ a * rho σ hσ v S h =
      rho σ hσ ((dOf σ a)⁻¹ • ((a : Matrix ι ι F) *ᵥ v)) ((a : Matrix ι ι F) * S *
        cj σ (a : Matrix ι ι F))
        (rho_cond_conj hσ _ _ (dOf_norm σ hσ a) h) * leviO σ hσ a := by
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1' : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  have hd := dOf_norm σ hσ a
  have hd0 : dOf σ a ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  apply UHo.ext_mat
  rw [UHo.mat_mul, UHo.mat_mul, leviO_mat, rho_mat, rho_mat, leviOMat, blk3_mul, blk3_mul]
  generalize ((a⁻¹ : GL ι F) : Matrix ι ι F) = Ai at h1 h1' h2 ⊢
  generalize dOf σ a = d at hd hd0 ⊢
  generalize (a : Matrix ι ι F) = A at h1 h1' h2 ⊢
  congr 1
  blk_close
  case e_a12 =>
    simp [Matrix.mulVec, dotProduct, mul_inv_cancel₀ hd0]
  case e_a13 =>
    simp only [vecMulVec_zero, zero_vecMulVec, add_zero, zero_add, Matrix.one_mul, Matrix.mul_assoc,
      h2,
      Matrix.mul_one, zero_mul, vecMulVec_zero]
  case e_a23 =>
    have hdi : (σ d)⁻¹ = d := by
      have : σ d = d⁻¹ := eq_inv_of_mul_eq_one_left hd
      rw [this, inv_inv]
    have hsc : ∀ j, ∑ x, (∑ x1, σ (A x x1) * σ (v x1)) * σ (Ai j x) = σ (v j) := by
      intro j
      have e := congrFun (Matrix.mulVec_mulVec v Ai A) j
      rw [h1, Matrix.one_mulVec] at e
      have e2 := congrArg σ e
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hsc, hdi]

theorem lam_cond_mul (hσ : IsUnitaryInvolution σ) {y y' : ι → F} {T T' : Matrix ι ι F}
    (h : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0)
    (h' : T' + cj σ T' + vecMulVec (fun i => σ (y' i)) y' = 0) :
    (T + T' - vecMulVec (fun i => σ (y i)) y') + cj σ (T + T' - vecMulVec (fun i => σ (y i)) y') +
      vecMulVec (fun i => σ ((y + y') i)) (y + y') = 0 := by
  ext x z
  have e1 := congrFun (congrFun h x) z
  have e2 := congrFun (congrFun h' x) z
  simp [vecMulVec_apply, cj, hσ.invol] at e1 e2 ⊢
  linear_combination e1 + e2

theorem lam_mul (hσ : IsUnitaryInvolution σ) (y y' : ι → F) (T T' : Matrix ι ι F) (h h') :
    lam σ hσ y T h * lam σ hσ y' T' h' =
      lam σ hσ (y + y') (T + T' - vecMulVec (fun i => σ (y i)) y') (lam_cond_mul hσ h h') := by
  apply UHo.ext_mat
  rw [UHo.mat_mul, lam_mat, lam_mat, lam_mat, blk3_mul]
  congr 1
  blk_close

theorem rho_zero_zero (hσ : IsUnitaryInvolution σ) :
    rho σ hσ (0 : ι → F) 0 (by simp [cj_zero]) = 1 := by
  apply UHo.ext_mat
  rw [rho_mat, UHo.mat_one, blk3_one]
  congr 1 <;> (try simp) <;> rfl

theorem lam_zero_zero (hσ : IsUnitaryInvolution σ) :
    lam σ hσ (0 : ι → F) 0 (by simp [cj_zero]) = 1 := by
  apply UHo.ext_mat
  rw [lam_mat, UHo.mat_one, blk3_one]
  congr 1 <;> (try simp) <;> rfl

theorem vecMulVec_vecMul (hσ : IsUnitaryInvolution σ) (B : Matrix ι ι F) (u w : ι → F) :
    vecMulVec (fun x => σ ((u ᵥ* B) x)) (w ᵥ* B) = cj σ B * vecMulVec (fun i => σ (u i)) w * B := by
  ext x z
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, cj_apply, map_sum,
    map_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem lam_cond_conj (hσ : IsUnitaryInvolution σ) (Ai : Matrix ι ι F) (d : F) (hd : σ d * d = 1)
    {y : ι → F} {T : Matrix ι ι F} (h : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) :
    cj σ Ai * T * Ai + cj σ (cj σ Ai * T * Ai) +
      vecMulVec (fun i => σ ((d • (y ᵥ* Ai)) i)) (d • (y ᵥ* Ai)) = 0 := by
  have e1 : cj σ (cj σ Ai * T * Ai) = cj σ Ai * cj σ T * Ai := by
    rw [cj_mul, cj_mul, cj_cj hσ.invol, Matrix.mul_assoc]
  have e2 : vecMulVec (fun i => σ ((d • (y ᵥ* Ai)) i)) (d • (y ᵥ* Ai)) =
      cj σ Ai * vecMulVec (fun i => σ (y i)) y * Ai := by
    rw [← vecMulVec_vecMul hσ]
    ext x z
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (σ ((y ᵥ* Ai) x) * (y ᵥ* Ai) z) * hd
  rw [e1, e2]
  calc cj σ Ai * T * Ai + cj σ Ai * cj σ T * Ai + cj σ Ai * vecMulVec (fun i => σ (y i)) y * Ai
      = cj σ Ai * (T + cj σ T + vecMulVec (fun i => σ (y i)) y) * Ai := by
        simp only [Matrix.mul_add, Matrix.add_mul]
    _ = 0 := by rw [h]; simp

theorem leviO_mul_lam (hσ : IsUnitaryInvolution σ) (a : GL ι F) (y : ι → F) (T : Matrix ι ι F) (h) :
    leviO σ hσ a * lam σ hσ y T h =
      lam σ hσ ((dOf σ a) • (y ᵥ* ((a⁻¹ : GL ι F) : Matrix ι ι F)))
        (cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * T * ((a⁻¹ : GL ι F) : Matrix ι ι F))
        (lam_cond_conj hσ _ _ (dOf_norm σ hσ a) h) * leviO σ hσ a := by
  have h1 : ((a⁻¹ : GL ι F) : Matrix ι ι F) * (a : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1' : (a : Matrix ι ι F) * ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : cj σ (a : Matrix ι ι F) * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  have h2' : cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F) * cj σ (a : Matrix ι ι F) = 1 := by
    rw [← cj_mul, h1', cj_one]
  have hd := dOf_norm σ hσ a
  have hd0 : dOf σ a ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  apply UHo.ext_mat
  rw [UHo.mat_mul, UHo.mat_mul, leviO_mat, lam_mat, lam_mat, leviOMat, blk3_mul, blk3_mul]
  generalize ((a⁻¹ : GL ι F) : Matrix ι ι F) = Ai at h1 h1' h2 h2' ⊢
  generalize dOf σ a = d at hd hd0 ⊢
  generalize (a : Matrix ι ι F) = A at h1 h1' h2 h2' ⊢
  congr 1
  blk_close
  case e_a21 =>
    have hA : ∀ z, ∑ x, (∑ x1, y x1 * Ai x1 x) * A x z = y z := by
      intro z
      have e := congrFun (Matrix.vecMul_vecMul y Ai A) z
      rw [h1, Matrix.vecMul_one] at e
      simp only [Matrix.vecMul, dotProduct] at e
      rw [← e]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hA]
  case e_a31 =>
    simp only [vecMulVec_zero, zero_vecMulVec, add_zero, zero_add, zero_mul, mul_zero,
      Matrix.mul_assoc, h1,
      Matrix.mul_one]
  case e_a32 =>
    have : d * σ d = 1 := by rw [mul_comm]; exact hd
    simp only [mul_assoc, this, one_mul]
    simp only [mul_comm]

theorem dOf_mul (a b : GL ι F) : dOf σ (a * b) = dOf σ a * dOf σ b := by
  have ha := det_ne_zero_gl a
  have hb := det_ne_zero_gl b
  simp only [dOf, Units.val_mul, det_mul, map_mul]
  field_simp

theorem leviO_mul (hσ : IsUnitaryInvolution σ) (a b : GL ι F) :
    leviO σ hσ a * leviO σ hσ b = leviO σ hσ (a * b) := by
  apply UHo.ext_mat
  rw [UHo.mat_mul, leviO_mat, leviO_mat, leviO_mat, leviOMat, leviOMat, leviOMat, blk3_mul,
    dOf_mul]
  congr 1
  all_goals simp [_root_.mul_inv_rev, cj_mul, Units.val_mul]

theorem leviO_one (hσ : IsUnitaryInvolution σ) : leviO σ hσ (1 : GL ι F) = 1 := by
  apply UHo.ext_mat
  rw [leviO_mat, leviOMat, UHo.mat_one, blk3_one]
  have : dOf σ (1 : GL ι F) = 1 := by simp [dOf]
  rw [this]
  congr 1 <;> simp [cj_one]

theorem leviO_inv (hσ : IsUnitaryInvolution σ) (a : GL ι F) :
    (leviO σ hσ a)⁻¹ = leviO σ hσ a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [leviO_mul, mul_inv_cancel, leviO_one]

theorem rho_mul_leviO (hσ : IsUnitaryInvolution σ) (a : GL ι F) (v : ι → F) (S : Matrix ι ι F) (h) :
    rho σ hσ v S h * leviO σ hσ a =
      leviO σ hσ a * rho σ hσ ((dOf σ a⁻¹)⁻¹ • (((a⁻¹ : GL ι F) : Matrix ι ι F) *ᵥ v))
        (((a⁻¹ : GL ι F) : Matrix ι ι F) * S * cj σ ((a⁻¹ : GL ι F) : Matrix ι ι F))
        (rho_cond_conj hσ _ _ (dOf_norm σ hσ a⁻¹) h) := by
  have e := leviO_mul_rho hσ a⁻¹ v S h
  have h3 : leviO σ hσ a * leviO σ hσ a⁻¹ = 1 := by rw [leviO_mul, mul_inv_cancel, leviO_one]
  have h4 : leviO σ hσ a⁻¹ * leviO σ hσ a = 1 := by rw [leviO_mul, inv_mul_cancel, leviO_one]
  calc rho σ hσ v S h * leviO σ hσ a
      = (leviO σ hσ a * leviO σ hσ a⁻¹) * rho σ hσ v S h * leviO σ hσ a := by rw [h3, one_mul]
    _ = leviO σ hσ a * (leviO σ hσ a⁻¹ * rho σ hσ v S h) * leviO σ hσ a := by simp only [mul_assoc]
    _ = _ := by rw [e]; simp only [mul_assoc, h4, mul_one]

theorem lam_mul_leviO (hσ : IsUnitaryInvolution σ) (a : GL ι F) (y : ι → F) (T : Matrix ι ι F) (h) :
    lam σ hσ y T h * leviO σ hσ a =
      leviO σ hσ a * lam σ hσ ((dOf σ a⁻¹) • (y ᵥ* (((a⁻¹)⁻¹ : GL ι F) : Matrix ι ι F)))
        (cj σ (((a⁻¹)⁻¹ : GL ι F) : Matrix ι ι F) * T * (((a⁻¹)⁻¹ : GL ι F) : Matrix ι ι F))
        (lam_cond_conj hσ _ _ (dOf_norm σ hσ a⁻¹) h) := by
  have e := leviO_mul_lam hσ a⁻¹ y T h
  have h3 : leviO σ hσ a * leviO σ hσ a⁻¹ = 1 := by rw [leviO_mul, mul_inv_cancel, leviO_one]
  have h4 : leviO σ hσ a⁻¹ * leviO σ hσ a = 1 := by rw [leviO_mul, inv_mul_cancel, leviO_one]
  calc lam σ hσ y T h * leviO σ hσ a
      = (leviO σ hσ a * leviO σ hσ a⁻¹) * lam σ hσ y T h * leviO σ hσ a := by rw [h3, one_mul]
    _ = leviO σ hσ a * (leviO σ hσ a⁻¹ * lam σ hσ y T h) * leviO σ hσ a := by simp only [mul_assoc]
    _ = _ := by rw [e]; simp only [mul_assoc, h4, mul_one]

theorem rho_congr (hσ : IsUnitaryInvolution σ) {v v' : ι → F} {S S' : Matrix ι ι F} (hv : v = v')
    (hS : S = S') (h h') : rho σ hσ v S h = rho σ hσ v' S' h' := by
  subst hv hS; rfl

theorem lam_congr (hσ : IsUnitaryInvolution σ) {y y' : ι → F} {T T' : Matrix ι ι F} (hy : y = y')
    (hT : T = T') (h h') : lam σ hσ y T h = lam σ hσ y' T' h' := by
  subst hy hT; rfl

theorem rho_inv_cond (hσ : IsUnitaryInvolution σ) {v : ι → F} {S : Matrix ι ι F}
    (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) :
    (-S - vecMulVec v (fun i => σ (v i))) + cj σ (-S - vecMulVec v (fun i => σ (v i))) +
      vecMulVec (-v) (fun i => σ ((-v) i)) = 0 := by
  ext x y
  have e1 := congrFun (congrFun h x) y
  simp [vecMulVec_apply, cj, hσ.invol] at e1 ⊢
  linear_combination -e1

theorem rho_inv (hσ : IsUnitaryInvolution σ) (v : ι → F) (S : Matrix ι ι F) (h) :
    (rho σ hσ v S h)⁻¹ = rho σ hσ (-v) (-S - vecMulVec v (fun i =>
      σ (v i))) (rho_inv_cond hσ h) := by
  apply inv_eq_of_mul_eq_one_right
  rw [rho_mul]
  rw [← rho_zero_zero hσ]
  apply rho_congr hσ (by simp)
  ext x y
  simp [vecMulVec_apply]
  ring

theorem lam_inv_cond (hσ : IsUnitaryInvolution σ) {y : ι → F} {T : Matrix ι ι F}
    (h : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0) :
    (-T - vecMulVec (fun i => σ (y i)) y) + cj σ (-T - vecMulVec (fun i => σ (y i)) y) +
      vecMulVec (fun i => σ ((-y) i)) (-y) = 0 := by
  ext x z
  have e1 := congrFun (congrFun h x) z
  simp [vecMulVec_apply, cj, hσ.invol] at e1 ⊢
  linear_combination -e1

theorem lam_inv (hσ : IsUnitaryInvolution σ) (y : ι → F) (T : Matrix ι ι F) (h) :
    (lam σ hσ y T h)⁻¹ = lam σ hσ (-y) (-T - vecMulVec (fun i =>
      σ (y i)) y) (lam_inv_cond hσ h) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lam_mul]
  rw [← lam_zero_zero hσ]
  apply lam_congr hσ (by simp)
  ext x z
  simp [vecMulVec_apply]
  ring

end NikolovSegal.Quasisimple.Width.SU
