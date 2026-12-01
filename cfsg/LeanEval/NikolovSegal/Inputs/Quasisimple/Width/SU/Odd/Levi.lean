module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Omega
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Levi

/-!
# Levi factor of `SU_{2m+1}` (node `wSU-odd-levi`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Embedding of `3 × 3` matrices acting on the plane `(e_i, w, f_i)`. -/
@[expose] def plane3 (i : ι) (X : Matrix (Fin 3) (Fin 3) F) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) F :=
  blk3 (1 + (X 0 0 - 1) • Matrix.single i i (1 : F)) (X 0 1 • (Pi.single i 1 : ι → F))
    (X 0 2 • Matrix.single i i (1 : F)) (X 1 0 • (Pi.single i 1 : ι → F)) (X 1 1)
    (X 1 2 • (Pi.single i 1 : ι → F)) (X 2 0 • Matrix.single i i (1 : F))
    (X 2 1 • (Pi.single i 1 : ι → F)) (1 + (X 2 2 - 1) • Matrix.single i i (1 : F))

theorem single_mulVec_ei (i : ι) :
    Matrix.single i i (1 : F) *ᵥ (Pi.single i 1 : ι → F) = (Pi.single i 1 : ι → F) := by
  ext x
  by_cases hx : x = i
  · subst hx; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  · have hx' : ¬ i = x := fun h => hx h.symm
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, hx, hx']

theorem ei_vecMul_single (i : ι) :
    (Pi.single i 1 : ι → F) ᵥ* Matrix.single i i (1 : F) = (Pi.single i 1 : ι → F) := by
  ext x
  by_cases hx : x = i
  · subst hx; simp [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
  · have hx' : ¬ i = x := fun h => hx h.symm
    simp [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply, hx, hx']

theorem ei_dot_ei (i : ι) : (Pi.single i 1 : ι → F) ⬝ᵥ (Pi.single i 1 : ι → F) = 1 := by
  simp [dotProduct, Pi.single_apply]

theorem ei_vecMulVec (i : ι) :
    vecMulVec (Pi.single i 1 : ι → F) (Pi.single i 1 : ι → F) = Matrix.single i i (1 : F) := by
  ext x y
  by_cases hx : x = i
  · by_cases hy : y = i
    · subst hx; subst hy; simp [vecMulVec_apply]
    · have hy' : ¬ i = y := fun h => hy h.symm
      simp [vecMulVec_apply, Matrix.single_apply, Pi.single_apply, hx, hy, hy']
  · have hx' : ¬ i = x := fun h => hx h.symm
    simp [vecMulVec_apply, Matrix.single_apply, Pi.single_apply, hx, hx']

theorem plane3_mul (i : ι) (X Y : Matrix (Fin 3) (Fin 3) F) :
    plane3 i X * plane3 i Y = plane3 i (X * Y) := by
  have hE : Matrix.single i i (1 : F) * Matrix.single i i (1 : F) = Matrix.single i i (1 : F) := by
    rw [Matrix.single_mul_single_same, mul_one]
  have m : ∀ a b, (X * Y) a b = X a 0 * Y 0 b + X a 1 * Y 1 b + X a 2 * Y 2 b := by
    intro a b; simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [plane3, plane3, blk3_mul]
  unfold plane3
  simp only [m]
  congr 1
  all_goals simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hE,
    Matrix.one_mul, Matrix.mul_one, Matrix.vecMul_add, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.smul_mulVec,
    Matrix.vecMul_smul, Matrix.smul_vecMul, Matrix.mulVec_smul, Matrix.one_mulVec,
      Matrix.vecMul_one,
    vecMulVec_smul, smul_vecMulVec, ei_vecMulVec, single_mulVec_ei, ei_vecMul_single, ei_dot_ei,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  all_goals first | ring1 | module

theorem cj_single (hσ : IsUnitaryInvolution σ) (i : ι) (c : F) :
    cj σ (Matrix.single i i c) = Matrix.single i i (σ c) := by
  ext x y
  by_cases h : x = i ∧ y = i
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have : ¬ (y = i ∧ x = i) := fun h' => h ⟨h'.2, h'.1⟩
    have h2 : ¬ (i = x ∧ i = y) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    simp [Matrix.single_apply, h2]
    intro h1 h3; exact absurd ⟨h3, h1⟩ h2

theorem σ_ei (hσ : IsUnitaryInvolution σ) (i x : ι) :
    σ ((Pi.single i 1 : ι → F) x) = (Pi.single i 1 : ι → F) x := by
  by_cases h : x = i
  · subst h; simp
  · simp [Pi.single_apply, h]

/-- Radical elements in the plane of the index `i`. -/
@[expose] noncomputable def rhoP (hσ : IsUnitaryInvolution σ) (i : ι) (a s : F)
    (h : s + σ s + a * σ a = 0) : UHo σ ι :=
  rho σ hσ (a • (Pi.single i 1 : ι → F)) (s • Matrix.single i i (1 : F)) (by
    rw [cj_smul, cj_single hσ, map_one]
    have : vecMulVec (a • (Pi.single i 1 : ι → F)) (fun j => σ ((a • (Pi.single i 1 : ι → F)) j)) =
        (a * σ a) • Matrix.single i i (1 : F) := by
      rw [← ei_vecMulVec i]
      ext x y; simp [vecMulVec_apply, σ_ei hσ]; ring
    rw [this, ← add_smul, ← add_smul]
    rw [h, zero_smul])

@[expose] noncomputable def lamP (hσ : IsUnitaryInvolution σ) (i : ι) (b t : F)
    (h : t + σ t + σ b * b = 0) : UHo σ ι :=
  lam σ hσ (b • (Pi.single i 1 : ι → F)) (t • Matrix.single i i (1 : F)) (by
    rw [cj_smul, cj_single hσ, map_one]
    have : vecMulVec (fun j => σ ((b • (Pi.single i 1 : ι → F)) j)) (b • (Pi.single i 1 : ι → F)) =
        (σ b * b) • Matrix.single i i (1 : F) := by
      rw [← ei_vecMulVec i]
      ext x y; simp [vecMulVec_apply, σ_ei hσ]; ring
    rw [this, ← add_smul, ← add_smul]
    rw [h, zero_smul])

theorem rhoP_mat (hσ : IsUnitaryInvolution σ) (i : ι) (a s : F) (h) :
    UHo.mat (rhoP hσ i a s h) = plane3 i !![1, a, s; 0, 1, -σ a; 0, 0, 1] := by
  unfold rhoP
  rw [rho_mat, plane3]
  congr 1
  all_goals first | (simp; done) | (ext x; simp [σ_ei hσ]; done)

theorem lamP_mat (hσ : IsUnitaryInvolution σ) (i : ι) (b t : F) (h) :
    UHo.mat (lamP hσ i b t h) = plane3 i !![1, 0, 0; b, 1, 0; t, -σ b, 1] := by
  unfold lamP
  rw [lam_mat, plane3]
  congr 1
  all_goals first | (simp; done) | (ext x; simp [σ_ei hσ]; done)

theorem torusUnit_inv (i : ι) (δ : Fˣ) :
    ((torusUnit i δ)⁻¹ : GL ι F) = torusUnit i δ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  change diagonal (Function.update (1 : ι → F) i (δ : F)) *
    diagonal (Function.update (1 : ι → F) i ((δ⁻¹ : Fˣ) : F)) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext x
  by_cases hx : x = i
  · subst hx; simp
  · simp [Function.update_of_ne hx]

theorem leviOMat_torus (hσ : IsUnitaryInvolution σ) (i : ι) (δ : Fˣ) :
    leviOMat σ (torusUnit i δ) = plane3 i !![(δ : F), 0, 0; 0, σ δ / δ, 0; 0, 0, (σ δ)⁻¹] := by
  have hc : cj σ (((torusUnit i δ⁻¹ : GL ι F)) : Matrix ι ι F) =
      1 + ((σ δ)⁻¹ - 1) • Matrix.single i i (1 : F) := by
    change cj σ (diagonal (Function.update (1 : ι → F) i ((δ⁻¹ : Fˣ) : F))) = _
    rw [diagonal_update_eq, cj_add, cj_one, cj_smul, cj_single hσ, map_one]
    simp [map_sub, map_one, map_inv₀]
  have hd : dOf σ (torusUnit i δ) = σ δ / δ := by
    simp [dOf, det_torusUnit]
  rw [leviOMat, torusUnit_inv, hc, hd, plane3]
  change blk3 (diagonal (Function.update (1 : ι → F) i (δ : F))) _ _ _ _ _ _ _ _ = _
  rw [diagonal_update_eq]
  congr 1 <;> simp

theorem W3 (a ab s sb : F) (hs : s + sb + a * ab = 0) (h0 : s ≠ 0) (h0' : sb ≠ 0) :
    !![1, a, s; 0, 1, -ab; 0, 0, 1] * !![1, 0, 0; ab / sb, 1, 0; 1 / sb, -(a / s), 1] *
      !![1, a * sb / s, s; 0, 1, -(ab * s / sb); 0, 0, 1] =
        !![0, 0, s; 0, -sb / s, 0; 1 / sb, 0, 0] := by
  have hsb : sb = -s - a * ab := by linear_combination hs
  subst hsb
  have h0''' : -s - ab * a ≠ 0 := by intro h; apply h0'; linear_combination h
  have h0'' : -(ab * a) - s ≠ 0 := by intro h; apply h0'; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
    ring

theorem exists_norm_neg_trace (hσ : IsUnitaryInvolution σ) (s : F) : ∃ a : F, s + σ s + a * σ a =
    0 := by
  obtain ⟨c, hc⟩ := hσ.exists_norm (d := -(s + σ s)) (by rw [map_neg, map_add, hσ.invol]; ring)
  exact ⟨σ c, by rw [hσ.invol]; linear_combination hc⟩

/-- Weyl element `ρ λ ρ` of the plane. -/
theorem weyl_mat (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (i : ι) (a s : F)
    (hs : s + σ s + a * σ a = 0) (h0 : s ≠ 0) (h0' : σ s ≠ 0) :
    ∃ w : UHo σ ι, UHo.mat w = plane3 i !![0, 0, s; 0, -σ s / s, 0; 1 / σ s, 0, 0] ∧
      Width.IsCommProd 9 w := by
  have hl : 1 / σ s + σ (1 / σ s) + σ (σ a / σ s) * (σ a / σ s) = 0 := by
    simp only [map_div₀, map_one, hσ.invol]
    field_simp
    linear_combination hs
  have hz : s + σ s + (a * σ s / s) * σ (a * σ s / s) = 0 := by
    simp only [map_div₀, map_mul, hσ.invol]
    have : a * σ s / s * (σ a * s / σ s) = a * σ a := by field_simp
    rw [this]; exact hs
  refine ⟨rhoP hσ i a s hs * lamP hσ i (σ a / σ s) (1 / σ s) hl * rhoP hσ i (a * σ s / s) s hz, ?_,
    ?_⟩
  · rw [UHo.mat_mul, UHo.mat_mul, rhoP_mat, lamP_mat, rhoP_mat, plane3_mul, plane3_mul]
    congr 1
    have := W3 a (σ a) s (σ s) hs h0 h0'
    simp only [map_div₀, hσ.invol, map_mul]
    exact this
  · have h3 := fun (v : ι → F) (S : Matrix ι ι F) (h) => rho_isCommProd_three hσ hcard v S h
    exact ((rho_isCommProd_three hσ hcard _ _ _).mul (lam_isCommProd_three hσ hcard _ _ _)).mul
      (rho_isCommProd_three hσ hcard _ _ _)

theorem leviO_torus_isCommProd (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (i : ι)
    (δ : Fˣ) : Width.IsCommProd 18 (leviO σ hσ (torusUnit i δ)) := by
  have hδ0 : (δ : F) ≠ 0 := δ.ne_zero
  have hδ0' : σ (δ : F) ≠ 0 := (map_ne_zero σ).2 hδ0
  obtain ⟨a, ha⟩ := exists_norm_neg_trace hσ (δ : F)
  obtain ⟨a2, ha2⟩ := exists_norm_neg_trace hσ (1 : F)
  obtain ⟨w1, hm1, hw1⟩ := weyl_mat hσ hcard i a δ ha hδ0 hδ0'
  obtain ⟨w2, hm2, hw2⟩ := weyl_mat hσ hcard i a2 1 ha2 one_ne_zero (by simp)
  have : leviO σ hσ (torusUnit i δ) = w1 * w2 := by
    apply UHo.ext_mat
    rw [leviO_mat, UHo.mat_mul, hm1, hm2, plane3_mul, leviOMat_torus hσ]
    congr 1
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
  rw [this]
  exact hw1.mul hw2

theorem leviO_congr (hσ : IsUnitaryInvolution σ) {a a' : GL ι F} (e : a = a') :
    leviO σ hσ a = leviO σ hσ a' := by subst e; rfl

/-- `SL_ι(F) → UHo`, `a ↦ ℓ(a)`. -/
@[expose] noncomputable def leviOSL (hσ : IsUnitaryInvolution σ) :
    SpecialLinearGroup ι F →* UHo σ ι where
  toFun a := leviO σ hσ (Matrix.SpecialLinearGroup.toGL a)
  map_one' := by
    rw [map_one]; exact leviO_one hσ
  map_mul' a b := by
    rw [map_mul]; exact (leviO_mul hσ _ _).symm

theorem leviO_isCommProd (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (a : GL ι F) :
    Width.IsCommProd 34 (leviO σ hσ a) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := hne
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := det_ne_zero_gl a
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hfac : leviO σ hσ a = leviO σ hσ a₀ * leviO σ hσ (torusUnit i δ) := by
    rw [leviO_mul]
    exact leviO_congr hσ (by rw [ha₀, inv_mul_cancel_right])
  rw [hfac]
  have h1 : Width.IsCommProd 16 (leviO σ hσ a₀) := by
    have := (sl_isCommProd_sixteen_gen hcard ⟨(a₀ : Matrix ι ι F), hdet₀⟩).map (leviOSL hσ)
    have e : leviOSL hσ ⟨(a₀ : Matrix ι ι F), hdet₀⟩ = leviO σ hσ a₀ := by
      show leviO σ hσ (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩) = leviO σ hσ a₀
      have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩ : GL ι F) = a₀ :=
        Units.ext rfl
      exact leviO_congr hσ hE
    rwa [e] at this
  exact h1.mul (leviO_torus_isCommProd hσ (by omega) i δ)

end NikolovSegal.Quasisimple.Width.SU
