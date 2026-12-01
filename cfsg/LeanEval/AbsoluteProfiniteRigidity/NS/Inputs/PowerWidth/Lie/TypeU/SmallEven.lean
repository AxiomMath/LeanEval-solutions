module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.SmallCore
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Main

/-! # `SU_{2m}(K)`, small `m`: bounded product of `q`-th powers (node `pw-lie-u`, helper for `Small`)

`UH σ ι = L · P⁺P⁻P⁺P⁻P⁺P⁻P⁺` (`uh_decomp`); `L = SL_ι(F)` is handled by `sl_powWidth`; a radical
element is a `p`-element (`p ∤ q`) or `[t, x]^{±1}` for the scalar torus element `t = levi(λ·1)`,
`λ ∈ Fix σ` of order prime to `q`, `λ² ≠ 1`. -/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width.SU NikolovSegal.Quasisimple.LargeField.U
  CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type} [Field F] {σ : F ≃+* F} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar matrix `λ·1` as an element of `GL`. -/
@[expose] def sclGLi (ι : Type) [Fintype ι] [DecidableEq ι] (l : Fˣ) : GL ι F :=
  Units.map (Matrix.scalar ι : F →+* Matrix ι ι F).toMonoidHom l

theorem sclGLi_coe (l : Fˣ) :
    ((sclGLi ι l : GL ι F) : Matrix ι ι F) = diagonal fun _ => (l : F) := rfl

theorem sclGLi_inv (l : Fˣ) : (sclGLi ι l : GL ι F)⁻¹ = sclGLi ι l⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  simp [sclGLi_coe, sclGLi]

theorem sclGLi_inv_coe (l : Fˣ) :
    (((sclGLi ι l : GL ι F)⁻¹ : GL ι F) : Matrix ι ι F) = diagonal fun _ => ((l⁻¹ : Fˣ) : F) := by
  rw [sclGLi_inv]; rfl

theorem det_sclGLi (l : Fˣ) :
    ((sclGLi ι l : GL ι F) : Matrix ι ι F).det = (l : F) ^ Fintype.card ι := by
  simp [sclGLi_coe, det_diagonal]

theorem cj_diagonal_fixed (c : F) (hc : σ c = c) :
    cj σ (diagonal fun _ : ι => c) = diagonal fun _ => c := by
  rw [cj_diagonal]; congr 1; ext; simp [hc]

theorem sclGLi_mul (l l' : Fˣ) : (sclGLi ι (l * l') : GL ι F) = sclGLi ι l * sclGLi ι l' := by
  simp [sclGLi]

theorem sclGLi_one : (sclGLi ι (1 : Fˣ) : GL ι F) = 1 := by simp [sclGLi]

theorem sclGLi_det_fixed (l : Fˣ) (hσl : σ (l : F) = l) :
    σ ((sclGLi ι l : GL ι F) : Matrix ι ι F).det = ((sclGLi ι l : GL ι F) : Matrix ι ι F).det := by
  rw [det_sclGLi, map_pow, hσl]

/-- The scalar Levi element. -/
@[expose] noncomputable def tScl (hσ : IsUnitaryInvolution σ) (l : Fˣ) (hσl : σ (l : F) = l) :
    UH σ ι :=
  levi hσ (sclGLi ι l) (sclGLi_det_fixed l hσl)

theorem tScl_mul (hσ : IsUnitaryInvolution σ) (l l' : Fˣ) (h : σ (l : F) = l) (h' : σ (l' : F) = l') :
    tScl hσ (ι := ι) (l * l') (by rw [Units.val_mul, map_mul, h, h']) =
      tScl hσ l h * tScl hσ l' h' := by
  unfold tScl
  rw [← levi_mul hσ _ _ _ _ (by rw [← sclGLi_mul]; exact sclGLi_det_fixed (l * l') (by rw [Units.val_mul, map_mul, h, h']))]
  exact levi_congr hσ (sclGLi_mul l l') _ _

theorem tScl_one (hσ : IsUnitaryInvolution σ) :
    tScl hσ (ι := ι) (1 : Fˣ) (by simp) = 1 := by
  apply UH.ext_mat
  simp [tScl, levi_mat, leviMat, UH.mat_one, fromBlocks_one, cj_one, sclGLi_one]

theorem tScl_congr (hσ : IsUnitaryInvolution σ) {l l' : Fˣ} (e : l = l') (h : σ (l : F) = l)
    (h' : σ (l' : F) = l') : tScl hσ (ι := ι) l h = tScl hσ l' h' := by subst e; rfl

theorem tScl_pow (hσ : IsUnitaryInvolution σ) (l : Fˣ) (h : σ (l : F) = l) (n : ℕ) :
    (tScl hσ (ι := ι) l h) ^ n = tScl hσ (l ^ n) (by rw [Units.val_pow_eq_pow_val, map_pow, h]) := by
  induction n with
  | zero =>
    rw [pow_zero, tScl_congr hσ (ι := ι) (pow_zero l) _ (by simp)]
    exact (tScl_one (ι := ι) hσ).symm
  | succ n ih =>
    rw [pow_succ, ih, ← tScl_mul hσ (ι := ι) _ _ (by rw [Units.val_pow_eq_pow_val, map_pow, h]) h]
    exact tScl_congr hσ (pow_succ l n).symm _ _

theorem orderOf_tScl_dvd (hσ : IsUnitaryInvolution σ) (l : Fˣ) (h : σ (l : F) = l) :
    orderOf (tScl hσ (ι := ι) l h) ∣ orderOf l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [tScl_pow]
  simp_rw [pow_orderOf_eq_one]
  exact tScl_one hσ

/-- Scalar multiple of a skew-hermitian matrix by a fixed scalar. -/
@[expose] def skewSmul (c : F) (hc : σ c = c) (X : skew σ ι) : skew σ ι :=
  ⟨c • (X : Matrix ι ι F), by
    rw [mem_skew, cj_smul, hc, (mem_skew σ).1 X.2, smul_neg]⟩

theorem skewSmul_coe (c : F) (hc : σ c = c) (X : skew σ ι) :
    ((skewSmul c hc X : skew σ ι) : Matrix ι ι F) = c • (X : Matrix ι ι F) := rfl

theorem skewConj_scl (hσ : IsUnitaryInvolution σ) (l : Fˣ) (h : σ (l : F) = l) (X : skew σ ι) :
    ((skewConj hσ ((sclGLi ι l : GL ι F) : Matrix ι ι F) X : skew σ ι) : Matrix ι ι F) =
      ((l : F) ^ 2) • (X : Matrix ι ι F) := by
  rw [skewConj_coe, sclGLi_coe, cj_diagonal_fixed _ h]
  ext i j
  simp [diagonal_mul, mul_diagonal, sq]
  ring

theorem skewConj'_scl (hσ : IsUnitaryInvolution σ) (l : Fˣ) (h : σ (l : F) = l) (X : skew σ ι) :
    ((skewConj' hσ (((sclGLi ι l : GL ι F)⁻¹ : GL ι F) : Matrix ι ι F) X : skew σ ι) :
      Matrix ι ι F) = (((l⁻¹ : Fˣ) : F) ^ 2) • (X : Matrix ι ι F) := by
  have h' : σ ((l⁻¹ : Fˣ) : F) = ((l⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h]
  rw [skewConj'_coe, sclGLi_inv_coe, cj_diagonal_fixed _ h']
  ext i j
  simp [diagonal_mul, mul_diagonal, sq]
  ring

theorem uPl_isPowProd_two {q : ℕ} (hσ : IsUnitaryInvolution σ) (l : Fˣ) (hσl : σ (l : F) = l)
    (hord : Nat.Coprime (orderOf l) q) (hl2 : (l : F) ^ 2 ≠ 1) (S : skew σ ι) :
    IsPowProd q 2 (uPl σ S) := by
  set c : F := (l : F) ^ 2 - 1 with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 hl2
  have hσc : σ c = c := by rw [hc, map_sub, map_pow, hσl, map_one]
  have hσc' : σ c⁻¹ = c⁻¹ := by rw [map_inv₀, hσc]
  set X : skew σ ι := skewSmul c⁻¹ hσc' S with hX
  set t : UH σ ι := tScl hσ l hσl with ht
  have hcomm := comm_levi_uPl hσ (sclGLi ι l) (sclGLi_det_fixed l hσl) X
  have hS : skewConj hσ ((sclGLi ι l : GL ι F) : Matrix ι ι F) X - X = S := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub, skewConj_scl hσ l hσl, hX, skewSmul_coe, smul_smul, ← sub_smul]
    have : (l : F) ^ 2 * c⁻¹ - c⁻¹ = 1 := by
      field_simp
      exact hc.symm
    rw [this, one_smul]
  rw [hS] at hcomm
  have hord' : Nat.Coprime (orderOf t) q := Nat.Coprime.coprime_dvd_left (orderOf_tScl_dvd hσ l hσl) hord
  have h2 := (isPowProd_two_conj_mul_inv hord' (uPl σ X)).inv
  convert h2 using 1
  rw [← hcomm]
  simp [ht, tScl, mul_assoc]

theorem lMi_isPowProd_two {q : ℕ} (hσ : IsUnitaryInvolution σ) (l : Fˣ) (hσl : σ (l : F) = l)
    (hord : Nat.Coprime (orderOf l) q) (hl2 : (l : F) ^ 2 ≠ 1) (S : skew σ ι) :
    IsPowProd q 2 (lMi σ S) := by
  have hσl' : σ ((l⁻¹ : Fˣ) : F) = ((l⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hσl]
  set c : F := ((l⁻¹ : Fˣ) : F) ^ 2 - 1 with hc
  have hc1 : ((l⁻¹ : Fˣ) : F) ^ 2 ≠ 1 := by
    intro h
    apply hl2
    have : ((l⁻¹ : Fˣ) : F) ^ 2 * (l : F) ^ 2 = 1 := by
      rw [← mul_pow]; simp
    rwa [h, one_mul] at this
  have hc0 : c ≠ 0 := sub_ne_zero.2 hc1
  have hσc : σ c = c := by rw [hc, map_sub, map_pow, hσl', map_one]
  have hσc' : σ c⁻¹ = c⁻¹ := by rw [map_inv₀, hσc]
  set X : skew σ ι := skewSmul c⁻¹ hσc' S with hX
  set t : UH σ ι := tScl hσ l hσl with ht
  have hcomm := comm_levi_lMi hσ (sclGLi ι l) (sclGLi_det_fixed l hσl) X
  have hS : skewConj' hσ (((sclGLi ι l : GL ι F)⁻¹ : GL ι F) : Matrix ι ι F) X - X = S := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub, skewConj'_scl hσ l hσl, hX, skewSmul_coe, smul_smul, ← sub_smul]
    have : ((l⁻¹ : Fˣ) : F) ^ 2 * c⁻¹ - c⁻¹ = 1 := by
      field_simp
      exact hc.symm
    rw [this, one_smul]
  rw [hS] at hcomm
  have hord' : Nat.Coprime (orderOf t) q := Nat.Coprime.coprime_dvd_left (orderOf_tScl_dvd hσ l hσl) hord
  have h2 := (isPowProd_two_conj_mul_inv hord' (lMi σ X)).inv
  convert h2 using 1
  rw [← hcomm]
  simp [ht, tScl, mul_assoc]

section pel

variable [Nonempty ι] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem uPl_pow_sq (S : skew σ ι) : (uPl σ S) ^ (p ^ 2) = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  apply pow_prime_sq_eq_one_of_nilp
  show ((UH.mat (uPl σ S) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - 1) ^ 3 = 0
  have e : (fromBlocks 1 (S : Matrix ι ι F) 0 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - 1 =
      fromBlocks 0 (S : Matrix ι ι F) 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  rw [uPl_mat, e]
  simp [pow_succ, fromBlocks_multiply]

theorem lMi_pow_sq (S : skew σ ι) : (lMi σ S) ^ (p ^ 2) = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  apply pow_prime_sq_eq_one_of_nilp
  show ((UH.mat (lMi σ S) : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - 1) ^ 3 = 0
  have e : (fromBlocks 1 0 (S : Matrix ι ι F) 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - 1 =
      fromBlocks 0 0 (S : Matrix ι ι F) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  rw [lMi_mat, e]
  simp [pow_succ, fromBlocks_multiply]

end pel

theorem uh_powWidth_of_rad {q w m : ℕ} (hσ : IsUnitaryInvolution σ)
    (hsl : PowWidthLE (Matrix.SpecialLinearGroup (Fin (m + 1)) F) q 32)
    (hu : ∀ S : skew σ (Fin (m + 1)), IsPowProd q w (uPl σ S))
    (hl : ∀ S : skew σ (Fin (m + 1)), IsPowProd q w (lMi σ S)) :
    PowWidthLE (UH σ (Fin (m + 1))) q (32 + 7 * w) := by
  intro g
  have hg := uh_decomp hσ g
  rcases Set.mem_mul.1 hg with ⟨x7, hx7, y8, ⟨S8, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx7 with ⟨x6, hx6, y7, ⟨S7, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx6 with ⟨x5, hx5, y6, ⟨S6, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx5 with ⟨x4, hx4, y5, ⟨S5, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx4 with ⟨x3, hx3, y4, ⟨S4, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx3 with ⟨x2, hx2, y3, ⟨S3, rfl⟩, rfl⟩
  rcases Set.mem_mul.1 hx2 with ⟨x1, ⟨a, rfl⟩, y2, ⟨S2, rfl⟩, rfl⟩
  have h0 : IsPowProd q 32 (leviH hσ.invol a) := (hsl a).map (leviH hσ.invol)
  have := (((((((h0.mul (hu S2)).mul (hl S3)).mul (hu S4)).mul (hl S5)).mul (hu S6)).mul
    (hl S7)).mul (hu S8))
  exact this.mono (by omega)

end NikolovSegal.PowerWidth
