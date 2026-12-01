module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.RadGrp

/-!
# Action of Levi-semilinear conjugations on `R⁺` (node `om_lf_radact`)

`levGL a b H = diag(diag a, H, diag b)` and `omTw ℓ σ u = ℓ σ(u) ℓ⁻¹`.  The `(V₀,Y)`- and `(X,Y)`-blocks of
`omTw ℓ σ u` are `H σ(N) b⁻¹` and `a σ(T) b⁻¹`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Entrywise field automorphism on `GL`. -/
@[expose] def omMap (σ : K ≃+* K) : GL (OI m κ) K ≃* GL (OI m κ) K :=
  Units.mapEquiv (σ.mapMatrix (m := OI m κ)).toMulEquiv

theorem coe_omMap (σ : K ≃+* K) (g : GL (OI m κ) K) :
    ((omMap σ g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
      (g : Matrix (OI m κ) (OI m κ) K).map σ := rfl

/-- The Levi element `diag(diag a, H, diag b)`. -/
@[expose] def levGL (a b : Fin m → Kˣ) (H : GL κ K) : GL (OI m κ) K where
  val := Matrix.fromBlocks (Matrix.fromBlocks (Matrix.diagonal fun i => (a i : K)) 0 0
    (H : Matrix κ κ K)) 0 0 (Matrix.diagonal fun i => (b i : K))
  inv := Matrix.fromBlocks (Matrix.fromBlocks (Matrix.diagonal fun i => ((a i)⁻¹ : Kˣ)) 0 0
    ((H⁻¹ : GL κ K) : Matrix κ κ K)) 0 0 (Matrix.diagonal fun i => (((b i)⁻¹ : Kˣ) : K))
  val_inv := by
    have h1 : (Matrix.diagonal fun i => (a i : K)) * Matrix.diagonal (fun i => (((a i)⁻¹ : Kˣ) : K))
        = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp
    have h2 : (Matrix.diagonal fun i => (b i : K)) * Matrix.diagonal (fun i => (((b i)⁻¹ : Kˣ) : K))
        = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp
    have h3 : (H : Matrix κ κ K) * ((H⁻¹ : GL κ K) : Matrix κ κ K) = 1 := by
      rw [← Units.val_mul]; simp
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h1, h2, h3, Matrix.fromBlocks_one]
  inv_val := by
    have h1 : Matrix.diagonal (fun i => (((a i)⁻¹ : Kˣ) : K)) * (Matrix.diagonal fun i => (a i : K))
        = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp
    have h2 : Matrix.diagonal (fun i => (((b i)⁻¹ : Kˣ) : K)) * (Matrix.diagonal fun i => (b i : K))
        = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp
    have h3 : ((H⁻¹ : GL κ K) : Matrix κ κ K) * (H : Matrix κ κ K) = 1 := by
      rw [← Units.val_mul]; simp
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h1, h2, h3, Matrix.fromBlocks_one]

/-- `u ↦ ℓ σ(u) ℓ⁻¹`. -/
@[expose] def omTw (ℓ : GL (OI m κ) K) (σ : K ≃+* K) : GL (OI m κ) K →* GL (OI m κ) K where
  toFun u := ℓ * omMap σ u * ℓ⁻¹
  map_one' := by simp
  map_mul' u v := by simp [mul_assoc]

section levEntries

variable (a b : Fin m → Kˣ) (H : GL κ K)

theorem levGL_val : (levGL a b H : Matrix (OI m κ) (OI m κ) K) =
    Matrix.fromBlocks (Matrix.fromBlocks (Matrix.diagonal fun i => (a i : K)) 0 0
      (H : Matrix κ κ K)) 0 0 (Matrix.diagonal fun i => (b i : K)) := rfl

theorem levGL_inv_val : ((levGL a b H)⁻¹ : GL (OI m κ) K) =
    (⟨Matrix.fromBlocks (Matrix.fromBlocks (Matrix.diagonal fun i => ((a i)⁻¹ : Kˣ)) 0 0
    ((H⁻¹ : GL κ K) : Matrix κ κ K)) 0 0 (Matrix.diagonal fun i => (((b i)⁻¹ : Kˣ) : K)),
    (levGL a b H : Matrix (OI m κ) (OI m κ) K), (levGL a b H).inv_val, (levGL a b H).val_inv⟩ :
      GL (OI m κ) K) := rfl

theorem lev_VV (k k' : κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inr k')) = H k k' := by
  simp [levGL_val]
theorem lev_VX (k : κ) (i : Fin m) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i)) = 0 := by
  simp [levGL_val]
theorem lev_VY (k : κ) (j : Fin m) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j) = 0 := by
  simp [levGL_val]
theorem lev_XX (i i' : Fin m) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl i')) =
      (Matrix.diagonal fun i => (a i : K)) i i' := by
  simp [levGL_val]
theorem lev_XV (i : Fin m) (k : κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)) = 0 := by
  simp [levGL_val]
theorem lev_XY (i j : Fin m) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inr j) = 0 := by
  simp [levGL_val]

theorem levinv_XY (i j : Fin m) :
    ((levGL a b H)⁻¹ : GL (OI m κ) K).val (.inl (.inl i)) (.inr j) = 0 := by
  rw [levGL_inv_val]; simp
theorem levinv_VY (k : κ) (j : Fin m) :
    ((levGL a b H)⁻¹ : GL (OI m κ) K).val (.inl (.inr k)) (.inr j) = 0 := by
  rw [levGL_inv_val]; simp
theorem levinv_YY (j' j : Fin m) :
    ((levGL a b H)⁻¹ : GL (OI m κ) K).val (.inr j') (.inr j) =
      (Matrix.diagonal fun i => (((b i)⁻¹ : Kˣ) : K)) j' j := by
  rw [levGL_inv_val]; simp

end levEntries

theorem om_uN_omTw (M₀ : Matrix κ κ K) (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    uN (omTw (levGL a b H) σ u) =
      (H : Matrix κ κ K) * (uN u).map σ * Matrix.diagonal fun j => (((b j)⁻¹ : Kˣ) : K) := by
  ext k j
  simp only [uN, omTw, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Units.val_mul,
    coe_omMap, Matrix.mul_apply, Fintype.sum_sum_type, lev_VX, lev_VV, lev_VY, levinv_XY,
    levinv_VY, levinv_YY, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.map_apply]

theorem om_uT_omTw (M₀ : Matrix κ κ K) (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    uT (omTw (levGL a b H) σ u) =
      Matrix.diagonal (fun i => (a i : K)) * (uT u).map σ *
        Matrix.diagonal fun j => (((b j)⁻¹ : Kˣ) : K) := by
  ext i j
  simp only [uT, omTw, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Units.val_mul,
    coe_omMap, Matrix.mul_apply, Fintype.sum_sum_type, lev_XX, lev_XV, lev_XY, levinv_XY,
    levinv_VY, levinv_YY, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.map_apply]

end NikolovSegal.Quasisimple.LargeField.O
