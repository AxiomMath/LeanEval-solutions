module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Model
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.PSL
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Radical

/-!
# Width of the Levi factor (node `wSU-levi`)

`a ↦ ℓ(a)` is a homomorphism `SL_ι(F) → UH`, so `ℓ(a₀)` has width `≤ 16` (`sl_isCommProd_sixteen`).
A general Levi element is `ℓ(a₀) ℓ(t_δ)` with `t_δ = diag(δ,1,…)`, `δ = det a ∈ Fix σ`, and
`ℓ(t_δ) = diag(δ, δ⁻¹)` on the plane `(e_i, f_i)` is one commutator `[w, ℓ(t_s)]` where `w` swaps
`e_i ↔ f_i` (`e_i ↦ τ f_i`, `f_i ↦ σ(τ)⁻¹ e_i`, `σ τ = -τ`) and `σ(s) s = δ⁻¹`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Plane

/-- Embedding of `2 × 2` matrices acting on the plane `(e_i, f_i)`. -/
@[expose] def plane (i : ι) (X : Matrix (Fin 2) (Fin 2) F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  fromBlocks (1 + (X 0 0 - 1) • (Matrix.single i i (1 : F))) (X 0 1 • Matrix.single i i (1 : F))
    (X 1 0 • Matrix.single i i (1 : F)) (1 + (X 1 1 - 1) • Matrix.single i i (1 : F))

theorem plane_mul (i : ι) (X Y : Matrix (Fin 2) (Fin 2) F) :
    plane i X * plane i Y = plane i (X * Y) := by
  have hE : Matrix.single i i (1 : F) * Matrix.single i i (1 : F) = Matrix.single i i (1 : F) := by
    rw [Matrix.single_mul_single_same, mul_one]
  have m00 : (X * Y) 0 0 = X 0 0 * Y 0 0 + X 0 1 * Y 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have m01 : (X * Y) 0 1 = X 0 0 * Y 0 1 + X 0 1 * Y 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have m10 : (X * Y) 1 0 = X 1 0 * Y 0 0 + X 1 1 * Y 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have m11 : (X * Y) 1 1 = X 1 0 * Y 0 1 + X 1 1 * Y 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [plane, fromBlocks_multiply, m00, m01, m10, m11, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE, Matrix.one_mul, Matrix.mul_one]
  refine (fromBlocks_inj).2 ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- The skew-hermitian matrix `s E_{ii}` (`σ s = -s`). -/
def skewE (σ : F ≃+* F) (i : ι) (s : F) (hs : σ s = -s) : skew σ ι :=
  ⟨s • Matrix.single i i (1 : F), by
    rw [mem_skew, cj_smul, hs]
    have : cj σ (Matrix.single i i (1 : F)) = Matrix.single i i (1 : F) := by
      ext x y
      by_cases h : x = i ∧ y = i
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp [Matrix.single_apply, h, and_comm]
    rw [this]; simp⟩

theorem uPl_skewE (σ : F ≃+* F) (i : ι) (s : F) (hs : σ s = -s) :
    UH.mat (uPl σ (skewE σ i s hs)) = plane i !![1, s; 0, 1] := by
  rw [uPl_mat]
  simp [plane, skewE, fromBlocks_one]

theorem lMi_skewE (σ : F ≃+* F) (i : ι) (s : F) (hs : σ s = -s) :
    UH.mat (lMi σ (skewE σ i s hs)) = plane i !![1, 0; s, 1] := by
  rw [lMi_mat]
  simp [plane, skewE, fromBlocks_one]

end Plane

/-- `diag(1,…,δ,…,1)` (`δ` at the coordinate `i`) as an element of `GL_ι(F)`. -/
@[expose] noncomputable def torusUnit (i : ι) (δ : Fˣ) : GL ι F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal (Function.update (1 : ι → F) i (δ : F)))
    (by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp)

theorem det_torusUnit (i : ι) (δ : Fˣ) :
    ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := by
  change (diagonal (Function.update (1 : ι → F) i (δ : F))).det = δ
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

theorem diagonal_update_eq (i : ι) (d : F) :
    diagonal (Function.update (1 : ι → F) i d) = 1 + (d - 1) • Matrix.single i i (1 : F) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = i
    · subst hx; simp
    · simp [Function.update_of_ne hx, Matrix.single_apply, hx, Ne.symm hx]
  · have : ¬ (x = i ∧ y = i) := fun h => hxy (h.1.trans h.2.symm)
    simp [Matrix.diagonal_apply, hxy, Matrix.one_apply, Matrix.single_apply, this]
    intro h1 h2; exact absurd (h1.symm.trans h2) hxy

theorem leviMat_torus (hσ : IsUnitaryInvolution σ) (i : ι) (δ : Fˣ) (hδ : σ δ = δ) :
    leviMat σ (torusUnit i δ) = plane i !![(δ : F), 0; 0, (δ : F)⁻¹] := by
  have hinv : ((torusUnit i δ)⁻¹ : GL ι F) = torusUnit i δ⁻¹ := by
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
  rw [leviMat, hinv]
  have hc : cj σ (((torusUnit i δ⁻¹ : GL ι F)) : Matrix ι ι F) =
      ((torusUnit i δ⁻¹ : GL ι F) : Matrix ι ι F) := by
    change cj σ (diagonal (Function.update (1 : ι → F) i ((δ⁻¹ : Fˣ) : F))) =
      diagonal (Function.update (1 : ι → F) i ((δ⁻¹ : Fˣ) : F))
    rw [cj_diagonal]
    congr 1
    ext x
    by_cases hx : x = i
    · subst hx; simp [hδ]
    · simp [Function.update_of_ne hx]
  rw [hc]
  change fromBlocks (diagonal (Function.update (1 : ι → F) i (δ : F))) 0 0
    (diagonal (Function.update (1 : ι → F) i ((δ⁻¹ : Fˣ) : F))) = _
  rw [diagonal_update_eq, diagonal_update_eq, plane]
  simp

/-- (`wSU-levi-torus`) The torus element `ℓ(diag(δ,1,…))`, `δ ∈ Fix σ`, is a product of five
radical elements (Whitehead: `diag(δ,δ⁻¹) = w(s) w(s')`, `w(s) = u(s) l(-s⁻¹) u(s)`), hence of ten
commutators. -/
theorem levi_torus_isCommProd (hσ : IsUnitaryInvolution σ) (hcard : 2 ≤ Fintype.card ι) (i : ι)
    (δ : Fˣ) (hδ : σ δ = δ)
    (h : σ ((torusUnit i δ : GL ι F) : Matrix ι ι F).det =
      ((torusUnit i δ : GL ι F) : Matrix ι ι F).det) :
    Width.IsCommProd 10 (levi hσ (torusUnit i δ) h) := by
  obtain ⟨τ, hτ0, hτ⟩ := hσ.exists_traceZero
  have hστ : σ τ = -τ := by linear_combination hτ
  have hδ0 : (δ : F) ≠ 0 := δ.ne_zero
  set s : F := -(δ : F) * τ with hs
  set s' : F := τ with hs'
  have hs0 : s ≠ 0 := mul_ne_zero (neg_ne_zero.2 hδ0) hτ0
  have hσs : σ s = -s := by rw [hs, map_mul, map_neg, hδ, hστ]; ring
  have hσs' : σ s' = -s' := hστ
  have hσss : σ (s + s') = -(s + s') := by rw [map_add, hσs, hσs']; ring
  have hσt : σ (-s⁻¹) = -(-s⁻¹) := by rw [map_neg, map_inv₀, hσs]; simp
  have hσt' : σ (-s'⁻¹) = -(-s'⁻¹) := by rw [map_neg, map_inv₀, hσs']; simp
  have key : levi hσ (torusUnit i δ) h =
      uPl σ (skewE σ i s hσs) * lMi σ (skewE σ i (-s⁻¹) hσt) *
        uPl σ (skewE σ i (s + s') hσss) * lMi σ (skewE σ i (-s'⁻¹) hσt') *
          uPl σ (skewE σ i s' hσs') := by
    apply UH.ext_mat
    simp only [UH.mat_mul, levi_mat, leviMat_torus hσ i δ hδ, uPl_skewE, lMi_skewE, plane_mul]
    congr 1
    ext a b
    have hs'0 : s' ≠ 0 := hτ0
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | ring | (rw [hs]; ring)
  rw [key]
  exact ((((uPl_isCommProd_two hσ hcard _).mul (lMi_isCommProd_two hσ hcard _)).mul
    (uPl_isCommProd_two hσ hcard _)).mul (lMi_isCommProd_two hσ hcard _)).mul
    (uPl_isCommProd_two hσ hcard _)

theorem levi_congr (hσ : IsUnitaryInvolution σ) {a a' : GL ι F} (e : a = a') (h h') :
    levi hσ a h = levi hσ a' h' := by subst e; rfl

theorem levi_mul (hσ : IsUnitaryInvolution σ) (a b : GL ι F) (ha hb hab) :
    levi hσ (a * b) hab = levi hσ a ha * levi hσ b hb := by
  apply UH.ext_mat
  rw [UH.mat_mul]
  simp only [levi_mat, leviMat, _root_.mul_inv_rev, Units.val_mul, cj_mul, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem sl_isCommProd_sixteen_gen (hcard : 3 ≤ Fintype.card ι) (X : SpecialLinearGroup ι F) :
    Width.IsCommProd 16 X := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := Width.sl_isCommProd_sixteen (K := F) (n := Fintype.card ι) hcard (Width.slReindex e X)
  let f : SpecialLinearGroup (Fin (Fintype.card ι)) F →* SpecialLinearGroup ι F :=
    (Width.slReindex (K := F) e).symm.toMonoidHom
  have := h.map f
  simpa [f] using this

/-- (`wSU-levi-sl`) `SL_ι(F) → UH`, `a ↦ ℓ(a)`. -/
@[expose] noncomputable def leviSL (hσ : IsUnitaryInvolution σ) :
    SpecialLinearGroup ι F →* UH σ ι where
  toFun a := levi hσ (Matrix.SpecialLinearGroup.toGL a) (by
    change σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det
    rw [a.2, map_one])
  map_one' := by
    apply UH.ext_mat
    simp [levi_mat, leviMat, UH.mat_one, fromBlocks_one, cj_one]
  map_mul' a b :=
    (levi_congr hσ (map_mul (Matrix.SpecialLinearGroup.toGL (n := ι) (R := F)) a b) _ _).trans
      (levi_mul hσ _ _ _ _ (by
        rw [Units.val_mul, Matrix.det_mul]
        have ha : (a : Matrix ι ι F).det = 1 := a.2
        have hb : (b : Matrix ι ι F).det = 1 := b.2
        change σ ((a : Matrix ι ι F).det * (b : Matrix ι ι F).det) =
          (a : Matrix ι ι F).det * (b : Matrix ι ι F).det
        rw [ha, hb]; simp))

/-- (`wSU-levi-main`) Every Levi element is a product of 26 commutators (`|ι| ≥ 3`). -/
theorem levi_isCommProd (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (a : GL ι F)
    (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det) :
    Width.IsCommProd 26 (levi hσ a h) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := hne
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := by
    intro h0
    exact ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero h0
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  have hδ : σ δ = δ := by simpa [hδdef] using h
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hTσ : σ ((torusUnit i δ : GL ι F) : Matrix ι ι F).det =
      ((torusUnit i δ : GL ι F) : Matrix ι ι F).det := by rw [hdetT, hδ]
  have h₀σ : σ (a₀ : Matrix ι ι F).det = (a₀ : Matrix ι ι F).det := by rw [hdet₀, map_one]
  have hfac : levi hσ a h = levi hσ a₀ h₀σ * levi hσ (torusUnit i δ) hTσ := by
    rw [← levi_mul hσ a₀ _ h₀σ hTσ (by
      rw [show a₀ * torusUnit i δ = a by rw [ha₀, inv_mul_cancel_right]]; exact h)]
    exact levi_congr hσ (by rw [ha₀, inv_mul_cancel_right]) _ _
  rw [hfac]
  have h1 : Width.IsCommProd 16 (levi hσ a₀ h₀σ) := by
    have := (sl_isCommProd_sixteen_gen hcard ⟨(a₀ : Matrix ι ι F), hdet₀⟩).map (leviSL hσ)
    have e : leviSL hσ ⟨(a₀ : Matrix ι ι F), hdet₀⟩ = levi hσ a₀ h₀σ := by
      show levi hσ (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩) h₀σ =
        levi hσ a₀ h₀σ
      have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩ : GL ι F) = a₀ :=
        Units.ext rfl
      exact levi_congr hσ hE _ _
    rwa [e] at this
  exact h1.mul (levi_torus_isCommProd hσ (by omega) i δ hδ hTσ)

end NikolovSegal.Quasisimple.Width.SU
