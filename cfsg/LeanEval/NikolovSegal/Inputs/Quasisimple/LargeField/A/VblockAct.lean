module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.VblockAux

/-!
# Auxiliary: the action of `conj(c) * slStd` on the coordinates of `V`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- `diag(t,1,…,1)` as a function. -/
@[expose] def Dt (n : ℕ) (t : Kˣ) : Fin n → Kˣ := fun i => if i.val = 0 then t else 1

/-- diagonal element of `SL` -/
@[expose] noncomputable def dSL (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) : SL n K :=
  ⟨Matrix.diagonal fun i => (a i : K), by rw [Matrix.det_diagonal]; exact h⟩

theorem dSL_val (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    ((dSL a h : SL n K) : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i => (a i : K) := rfl

theorem dSL_inv_val (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    (((dSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) := by
  have h1 : (((dSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
      Matrix.diagonal (fun i => (a i : K)) = 1 :=
    congrArg Subtype.val (inv_mul_cancel (dSL a h))
  have hdd : (Matrix.diagonal (fun i => (a i : K)) * Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K))
      = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp
  calc (((dSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)
      = (((dSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
          (Matrix.diagonal (fun i => (a i : K)) * Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K)) :=
              by
        rw [hdd, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem conj_dSL_entry (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (g : SL n K) (i j : Fin n) :
    ((MulAut.conj (dSL a h) g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      (a i : K) * ((a j)⁻¹ : Kˣ) * (g : Matrix (Fin n) (Fin n) K) i j := by
  rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    dSL_inv_val, dSL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem slStd0_entry (t : Kˣ) (σ : K ≃+* K) (g : SL n K) (i j : Fin n) :
    ((slStd n K t σ 0 g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      (Dt n t i : K) * ((Dt n t j)⁻¹ : Kˣ) * σ ((g : Matrix (Fin n) (Fin n) K) i j) := by
  have e : slStd n K t σ 0 g =
      CatalogueBHigherLinearAction.slConjugation n K (diag1 n K t) (slFld σ g) := by
    simp [slStd]
  rw [e, CatalogueBHigherLinearAction.slConjugation_entry]
  have hv : (diag1 n K t).val = Matrix.diagonal fun i => (Dt n t i : K) := rfl
  have hinv : ((diag1 n K t)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i =>
      (((Dt n t i)⁻¹ : Kˣ) : K) := rfl
  rw [hv, hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have : ((slFld σ g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      σ ((g : Matrix (Fin n) (Fin n) K) i j) := rfl
  rw [this]
  ring

theorem slStd1_entry (t : Kˣ) (σ : K ≃+* K) (g : SL n K) (i j : Fin n) :
    ((slStd n K t σ 1 g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      (Dt n t i : K) * ((Dt n t j)⁻¹ : Kˣ) *
        σ (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) j i) := by
  have e : slStd n K t σ 1 g =
      CatalogueBHigherLinearAction.slConjugation n K (diag1 n K t) (slFld σ (slDual n K g)) := by
    simp [slStd]
  rw [e, CatalogueBHigherLinearAction.slConjugation_entry]
  have hv : (diag1 n K t).val = Matrix.diagonal fun i => (Dt n t i : K) := rfl
  have hinv : ((diag1 n K t)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i =>
      (((Dt n t i)⁻¹ : Kˣ) : K) := rfl
  rw [hv, hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have : ((slFld σ (slDual n K g) : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      σ (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) j i) := rfl
  rw [this]
  ring

theorem beta1_entry (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (i j : Fin n) :
    (((MulAut.conj (dSL a h * wAnti n K) * slStd n K t σ 1) g : SL n K) :
        Matrix (Fin n) (Fin n) K) i j =
      (a i : K) * ((a j)⁻¹ : Kˣ) * (wsg n K (Fin.rev i) * wsg n K (Fin.rev j) *
        ((Dt n t (Fin.rev i) : K) * ((Dt n t (Fin.rev j))⁻¹ : Kˣ)) *
          σ (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) (Fin.rev j) (Fin.rev i))) := by
  rw [map_mul, MulAut.mul_apply, MulAut.mul_apply, conj_dSL_entry]
  congr 1
  set Y := slStd n K t σ 1 g with hY
  have hYv : ((MulAut.conj (wAnti n K) Y : SL n K) : Matrix (Fin n) (Fin n) K) =
      wMat n K * ((Y : SL n K) : Matrix (Fin n) (Fin n) K) * (wMat n K).transpose := by
    rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      wAnti_inv_val]
    rfl
  have hYt : ((Y : SL n K) : Matrix (Fin n) (Fin n) K) =
      (Matrix.of fun p q => (Dt n t q : K) * ((Dt n t p)⁻¹ : Kˣ) *
        σ (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) p q)).transpose := by
    ext p q
    rw [hY, slStd1_entry]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hYv, hYt, wconj_entry]
  simp only [Matrix.of_apply]
  ring

section eps0

variable [Fact (2 ≤ n)]

theorem Dt_f0 (t : Kˣ) : Dt n t (f0 n) = t := by simp [Dt, f0_val]

theorem Dt_fl (t : Kˣ) : Dt n t (fl n) = 1 := by
  have hn2 := Fact.out (p := 2 ≤ n)
  have : ¬ (fl n).val = 0 := by rw [fl_val]; omega
  simp [Dt, this]

theorem Dt_mid (t : Kˣ) {j : Fin n} (hj : Mid j) : Dt n t j = 1 := by
  simp only [Mid] at hj; simp [Dt]; omega

/-- ε = 0 automorphism. -/
@[expose] noncomputable def beta0 (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) :
    MulAut (SL n K) := MulAut.conj (dSL a h) * slStd n K t σ 0

theorem beta0_entry (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (i j : Fin n) :
    ((beta0 a h t σ g : SL n K) : Matrix (Fin n) (Fin n) K) i j =
      (a i : K) * ((a j)⁻¹ : Kˣ) * ((Dt n t i : K) * ((Dt n t j)⁻¹ : Kˣ) *
        σ ((g : Matrix (Fin n) (Fin n) K) i j)) := by
  rw [beta0, MulAut.mul_apply, conj_dSL_entry, slStd0_entry]

theorem beta0_stab (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (hg : g ∈ Vgrp n K) : beta0 a h t σ g ∈ Vgrp n K := by
  rw [mem_Vgrp_iff] at hg ⊢
  intro i j hP
  rw [beta0_entry, hg i j hP]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply, hij]

theorem beta0_crow (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (j : Fin n) (hj : Mid j) :
    crow (beta0 a h t σ g) j = (a (f0 n) : K) * ((a j)⁻¹ : Kˣ) * (t : K) * σ (crow g j) := by
  unfold crow
  rw [beta0_entry, Dt_f0, Dt_mid t hj]
  simp; ring

theorem beta0_ccol (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (j : Fin n) (hj : Mid j) :
    ccol (beta0 a h t σ g) j = (a j : K) * ((a (fl n))⁻¹ : Kˣ) * σ (ccol g j) := by
  unfold ccol
  rw [beta0_entry, Dt_fl, Dt_mid t hj]
  simp

theorem beta0_ccor (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K) :
    ccor (beta0 a h t σ g) = (a (f0 n) : K) * ((a (fl n))⁻¹ : Kˣ) * (t : K) * σ (ccor g) := by
  unfold ccor
  rw [beta0_entry, Dt_fl, Dt_f0]
  simp; ring

theorem beta0_cz (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (z : K) :
    beta0 a h t σ (cz z) = cz ((a (f0 n) : K) * ((a (fl n))⁻¹ : Kˣ) * (t : K) * σ z) := by
  have hst := beta0_stab a h t σ _ (cz_mem z)
  apply eq_Vs' hst
  · intro j hj; rw [beta0_crow _ _ _ _ _ _ hj, crow_cz _ _ hj]; simp
  · intro j hj; rw [beta0_ccol _ _ _ _ _ _ hj, ccol_cz _ _ hj]; simp
  · rw [beta0_ccor, ccor_cz]

end eps0

section eps1

variable [Fact (2 ≤ n)]

theorem rev_f0 : Fin.rev (f0 n) = fl n := by
  have hn2 := Fact.out (p := 2 ≤ n)
  apply Fin.ext; simp only [Fin.val_rev, f0_val, fl_val] <;> omega

theorem rev_fl : Fin.rev (fl n) = f0 n := by
  have hn2 := Fact.out (p := 2 ≤ n)
  apply Fin.ext; simp only [Fin.val_rev, f0_val, fl_val] <;> omega

theorem rev_mid {j : Fin n} (hj : Mid j) : Mid (Fin.rev j) := by
  simp only [Mid] at hj ⊢; rw [Fin.val_rev]; omega

theorem wsg_f0 : wsg n K (f0 n) = revSign n K := by simp [wsg, f0_val]

theorem wsg_fl : wsg n K (fl n) = 1 := by
  have hn2 := Fact.out (p := 2 ≤ n)
  have : ¬ (fl n).val = 0 := by rw [fl_val]; omega
  simp [wsg, this]

theorem wsg_mid {j : Fin n} (hj : Mid j) : wsg n K j = 1 := by
  have : ¬ j.val = 0 := by simp only [Mid] at hj; omega
  simp [wsg, this]

/-- ε = 1 automorphism. -/
@[expose] noncomputable def beta1 (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) :
    MulAut (SL n K) := MulAut.conj (dSL a h * wAnti n K) * slStd n K t σ 1

theorem beta1_stab (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (hg : g ∈ Vgrp n K) : beta1 a h t σ g ∈ Vgrp n K := by
  have hgi := inv_mem hg
  rw [mem_Vgrp_iff] at hgi ⊢
  intro i j hP
  have hP' : ¬ ((Fin.rev j).val < (Fin.rev i).val ∧
      ((Fin.rev j).val = 0 ∨ (Fin.rev i).val + 1 = n)) := by
    rintro ⟨h1, h2⟩
    apply hP
    rw [Fin.val_rev, Fin.val_rev] at h1
    rw [Fin.val_rev, Fin.val_rev] at h2
    have := i.isLt; have := j.isLt
    refine ⟨by omega, ?_⟩
    omega
  rw [beta1, beta1_entry, hgi _ _ hP']
  by_cases hij : i = j
  · subst hij
    have h2 := wsg_mul_self (n := n) (K := K) (Fin.rev i)
    simp only [Matrix.one_apply_eq, map_one]
    rw [h2]; simp
  · have : Fin.rev j ≠ Fin.rev i := fun h => hij (Fin.rev_injective h).symm
    simp [Matrix.one_apply, this, hij]

theorem beta1_crow (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (hg : g ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    crow (beta1 a h t σ g) j = -((a (f0 n) : K) * ((a j)⁻¹ : Kˣ) * σ (ccol g (Fin.rev j))) := by
  have hr := rev_mid hj
  have e1 : ccol g⁻¹ (Fin.rev j) = - ccol g (Fin.rev j) := ccol_inv hg _ hr
  unfold crow
  rw [beta1, beta1_entry, rev_f0, wsg_fl, wsg_mid hr, Dt_fl, Dt_mid t hr]
  have : ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) (Fin.rev j) (fl n) = - ccol g (Fin.rev j) := e1
  rw [this]
  simp

theorem beta1_ccol (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (g : SL n K)
    (hg : g ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    ccol (beta1 a h t σ g) j = -((a j : K) * ((a (fl n))⁻¹ : Kˣ) * (revSign n K) * ((t⁻¹ : Kˣ) : K)
        *
      σ (crow g (Fin.rev j))) := by
  have hr := rev_mid hj
  have e1 : crow g⁻¹ (Fin.rev j) = - crow g (Fin.rev j) := crow_inv hg _ hr
  unfold ccol
  rw [beta1, beta1_entry, rev_fl, wsg_f0, wsg_mid hr, Dt_f0, Dt_mid t hr]
  have : ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) (f0 n) (Fin.rev j) = - crow g (Fin.rev j) := e1
  rw [this]
  simp
  ring

theorem beta1_ccor_cz (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (z : K) :
    ccor (beta1 a h t σ (cz z)) =
      -((a (f0 n) : K) * ((a (fl n))⁻¹ : Kˣ) * (revSign n K) * ((t⁻¹ : Kˣ) : K) * σ z) := by
  have e1 : ccor (cz z : SL n K)⁻¹ = - z := by rw [cz_inv, ccor_cz]
  unfold ccor
  rw [beta1, beta1_entry, rev_f0, rev_fl, wsg_fl, wsg_f0, Dt_fl, Dt_f0]
  have : (((cz z : SL n K)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) (f0 n) (fl n) = - z := e1
  rw [this]
  simp
  ring

theorem beta1_cz (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (t : Kˣ) (σ : K ≃+* K) (z : K) :
    beta1 a h t σ (cz z) =
      cz (-((a (f0 n) : K) * ((a (fl n))⁻¹ : Kˣ) * (revSign n K) * ((t⁻¹ : Kˣ) : K) * σ z)) := by
  have hst := beta1_stab a h t σ _ (cz_mem z)
  apply eq_Vs' hst
  · intro j hj; rw [beta1_crow _ _ _ _ _ (cz_mem z) _ hj, ccol_cz _ _ (rev_mid hj)]; simp
  · intro j hj; rw [beta1_ccol _ _ _ _ _ (cz_mem z) _ hj, crow_cz _ _ (rev_mid hj)]; simp
  · rw [beta1_ccor_cz]

end eps1

end NikolovSegal.Quasisimple.LargeField.A
