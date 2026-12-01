module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.BigCell
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Cell
public import LeanEval.Ore.Lie.POmegaMinus.Frame.Conj
public import LeanEval.Ore.Lie.POmegaMinus.Frame.Step
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Torus

/-!
# Escape, infrastructure: block characterisation of the cell and the frame condition

`CellB H` : the `E`-block of `H` is invertible and the pivot on the anisotropic plane is `1`.
`FrameCond g k ↔ CellB (k⁻¹ g k)` (for `k ∈ Iso`), and the explicit parametrisation
`H = umM D F (Gm D) · Lev(R) · upM Bu Cu Yu` of a cell element.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- the cell condition on a matrix -/
@[expose] def CellB (H : Matrix (Idx m) (Idx m) K) : Prop :=
  IsUnit (tEE H) ∧ tAA H = 1 + tAE H * (tEE H)⁻¹ * tEA H

theorem cellB_of_frameCond (b c : K) (g k : GL (Idx m) K) (hk : k ∈ Iso m K b c)
    (h : FrameCond b c g k) :
    CellB ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) := by
  obtain ⟨R, hR, hp⟩ := frame_to_blocks b c g k hk h
  refine ⟨?_, ?_⟩
  · rw [← hR]; exact R.isUnit
  · rw [hp, ← hR, Matrix.coe_units_inv]

theorem frameCond_of_cellB (b c : K) (g k : GL (Idx m) K) (hk : k ∈ Iso m K b c)
    (h : CellB ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)) :
    FrameCond b c g k := by
  refine (frameCond_conj b c (isoG_of_iso' b c hk) g).2 ?_
  set H : GL (Idx m) K := k⁻¹ * g * k with hH
  obtain ⟨hu, hpiv⟩ := h
  set R : Matrix (Fin m) (Fin m) K := tEE (H : Matrix (Idx m) (Idx m) K) with hRdef
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have hRR' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  rw [frameCond_one_iff]
  have hact : ∀ p q : Idx m, act H (Pi.single q 1) p = (H : Matrix (Idx m) (Idx m) K) p q := by
    intro p q; simp [act, Matrix.mulVec_single_one]
  refine ⟨?_, fun a => ?_⟩
  · have : (Matrix.of fun i j : Fin m => Bf b c (act H (Pi.single (.inl i) 1))
        (Pi.single (.inr (.inl j)) 1)) = Rᵀ := by
      ext i j
      rw [Matrix.of_apply, ← polar_eq_Bf, polar_f, hact]
      rfl
    rw [this, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero
  · set α : Fin m → K := R⁻¹ *ᵥ (tEA (H : Matrix (Idx m) (Idx m) K) *ᵥ Pi.single a 1) with hα
    set γ : Fin m → K := (fun j => (H : Matrix (Idx m) (Idx m) K) (.inr (.inl j)) (.inr (.inr a))) -
      tFE (H : Matrix (Idx m) (Idx m) K) *ᵥ α with hγ
    have hv : act H (Pi.single (.inr (.inr a)) 1) - Pi.single (.inr (.inr a)) 1 =
        (∑ i, α i • act H (Pi.single (.inl i) 1)) +
          ∑ j, γ j • (Pi.single (.inr (.inl j)) 1 : Idx m → K) := by
      have hRα : R *ᵥ α = tEA (H : Matrix (Idx m) (Idx m) K) *ᵥ Pi.single a 1 := by
        rw [hα, Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
      have hAα : tAE (H : Matrix (Idx m) (Idx m) K) *ᵥ α =
          (tAA (H : Matrix (Idx m) (Idx m) K) - 1) *ᵥ Pi.single a 1 := by
        rw [show tAA (H : Matrix (Idx m) (Idx m) K) - 1 =
          tAE (H : Matrix (Idx m) (Idx m) K) * R⁻¹ * tEA (H : Matrix (Idx m) (Idx m) K) by
            rw [hpiv]; abel, hα, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      ext p
      rcases p with l | l | s
      · have e1 := congrFun hRα l
        simp only [hRdef, Matrix.mulVec, dotProduct, tEE, tEA, Matrix.of_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e1
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hact,
          Pi.single_apply, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
          mul_ite, mul_one]
        simp only [act, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at *
        rw [← e1]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hact,
          Pi.single_apply, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
          mul_ite, mul_one, hγ, Pi.sub_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Sum.inr.injEq, Sum.inl.injEq]
        simp only [act, Matrix.mulVec, dotProduct, tFE, Matrix.of_apply, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have : ∀ c' : Fin m, α c' * (H : Matrix (Idx m) (Idx m) K) (.inr (.inl l)) (.inl c') =
            (H : Matrix (Idx m) (Idx m) K) (.inr (.inl l)) (.inl c') * α c' := fun _ => mul_comm _ _
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      · have e1 := congrFun hAα s
        simp only [Matrix.mulVec, dotProduct, tAE, tAA, Matrix.sub_apply, Matrix.of_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          sub_mul, Finset.sum_sub_distrib] at e1
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hact,
          Pi.single_apply, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero,
          mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [act, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply] at *
        simp only [reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, Sum.inr.injEq]
        rw [← e1]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hv]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl ⟨i, rfl⟩))) (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩)))

/-- (copy of the proof of `cell_core`, keeping the explicit factorisation) -/
theorem cell_core_explicit (b c : K) (h : GL (Idx m) K) (hI : h ∈ Iso m K b c)
    (hEE : tEE (h : Matrix (Idx m) (Idx m) K) = 1)
    (hpiv : tAA (h : Matrix (Idx m) (Idx m) K) =
      1 + tAE (h : Matrix (Idx m) (Idx m) K) * tEA (h : Matrix (Idx m) (Idx m) K)) :
    (h : Matrix (Idx m) (Idx m) K) =
      umM (tAE (h : Matrix (Idx m) (Idx m) K)) (tFE (h : Matrix (Idx m) (Idx m) K))
        (Gm b c (tAE (h : Matrix (Idx m) (Idx m) K))) *
      upM (tEA (h : Matrix (Idx m) (Idx m) K)) (tEF (h : Matrix (Idx m) (Idx m) K))
        (tAF (h : Matrix (Idx m) (Idx m) K) -
          tAE (h : Matrix (Idx m) (Idx m) K) * tEF (h : Matrix (Idx m) (Idx m) K)) ∧
    ∀ x : Fin m → K, x ⬝ᵥ (tFE (h : Matrix (Idx m) (Idx m) K) *ᵥ x) +
      QA b c (tAE (h : Matrix (Idx m) (Idx m) K) *ᵥ x) = 0 := by
  set M : Matrix (Idx m) (Idx m) K := (h : Matrix (Idx m) (Idx m) K) with hM
  have hI' := (iso_blocks b c h).1 hI
  rw [← hM, hEE] at hI'
  simp only [Matrix.one_mulVec] at hI'
  have Zid := cell_Zid b c hI' hpiv
  have Wid := cell_Wid b c hI'
  have i0 := cell_i0 b c hI'
  refine ⟨?_, i0⟩
  rw [umM, upM, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3,
    tFF_blk3]
  conv_lhs => rw [← blk3_toBlk M]
  congr 1 <;> simp [hEE, hpiv, Zid, Wid] <;> first | abel | noncomm_ring

theorem levMat_eq_blk3 (A B : Matrix (Fin m) (Fin m) K) :
    (levMat A B : Matrix (Idx m) (Idx m) K) = blk3 A 0 0 0 1 0 0 0 B := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [levMat, blk3, Matrix.one_apply]

theorem levMat_mul_umM (R : Matrix (Fin m) (Fin m) K) (hRR : R * R⁻¹ = 1) (hRR' : R⁻¹ * R = 1)
    (b c : K) (D₁ : Matrix (Fin 2) (Fin m) K) (F₁ : Matrix (Fin m) (Fin m) K) :
    levMat R (R⁻¹)ᵀ * umM D₁ F₁ (Gm b c D₁) =
      umM (D₁ * R⁻¹) ((R⁻¹)ᵀ * F₁ * R⁻¹) (Gm b c (D₁ * R⁻¹)) * levMat R (R⁻¹)ᵀ := by
  rw [levMat_eq_blk3, umM, umM, mul_blocks, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3,
    tFF_blk3]
  congr 1
  all_goals first
    | simp
    | skip
  · rw [Matrix.mul_assoc, hRR', Matrix.mul_one]
  · rw [Matrix.mul_assoc _ R⁻¹, hRR', Matrix.mul_one]
  · simp only [Gm, Matrix.transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- explicit parametrisation of a cell element (`D = AE·R⁻¹`, `F = FE·R⁻¹`, `Bu = R⁻¹·EA`, `Cu = R⁻¹·EF`) -/
theorem cell_explicit (b c : K) (H : GL (Idx m) K) (hI : H ∈ Iso m K b c)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K)) :
    ∃ (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (Bu : Matrix (Fin m) (Fin 2) K)
      (Cu : Matrix (Fin m) (Fin m) K) (Yu : Matrix (Fin 2) (Fin m) K),
      (H : Matrix (Idx m) (Idx m) K) =
        umM D F (Gm b c D) * levMat (tEE (H : Matrix (Idx m) (Idx m) K))
          ((tEE (H : Matrix (Idx m) (Idx m) K))⁻¹)ᵀ * upM Bu Cu Yu ∧
      (∀ x : Fin m → K, x ⬝ᵥ (F *ᵥ x) + QA b c (D *ᵥ x) = 0) ∧
      D = tAE (H : Matrix (Idx m) (Idx m) K) * (tEE (H : Matrix (Idx m) (Idx m) K))⁻¹ ∧
      F = tFE (H : Matrix (Idx m) (Idx m) K) * (tEE (H : Matrix (Idx m) (Idx m) K))⁻¹ ∧
      Bu = (tEE (H : Matrix (Idx m) (Idx m) K))⁻¹ * tEA (H : Matrix (Idx m) (Idx m) K) ∧
      Cu = (tEE (H : Matrix (Idx m) (Idx m) K))⁻¹ * tEF (H : Matrix (Idx m) (Idx m) K) := by

  classical
  obtain ⟨hu, hpiv⟩ := hC
  set M : Matrix (Idx m) (Idx m) K := (H : Matrix (Idx m) (Idx m) K) with hM
  set R : Matrix (Fin m) (Fin m) K := tEE M with hRdef
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hu
  let Rg : GL (Fin m) K := Matrix.GeneralLinearGroup.mk'' R hdet
  have hRg : (Rg : Matrix (Fin m) (Fin m) K) = R := rfl
  have hRgi : ((Rg⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = R⁻¹ := by
    rw [Matrix.coe_units_inv, hRg]
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hRR' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hdet
  set h₁ : GL (Idx m) K := lev Rg⁻¹ * H with hh₁
  have hI₁ : h₁ ∈ Iso m K b c := Subgroup.mul_mem _ (lev_mem_iso b c _) hI
  have hmat : (h₁ : Matrix (Idx m) (Idx m) K) =
      (lev Rg⁻¹ : Matrix (Idx m) (Idx m) K) * M := rfl
  rw [lev_eq_blk3, mul_blocks] at hmat
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3,
    tFF_blk3] at hmat
  have e1 : tEE (h₁ : Matrix (Idx m) (Idx m) K) = 1 := by
    rw [hmat, tEE_blk3]; simpa [hRgi] using hRR'
  have e2 : tAE (h₁ : Matrix (Idx m) (Idx m) K) = tAE M := by
    rw [hmat, tAE_blk3]; simp
  have e3 : tEA (h₁ : Matrix (Idx m) (Idx m) K) = R⁻¹ * tEA M := by
    rw [hmat, tEA_blk3]; simp [hRgi]
  have e3' : tEF (h₁ : Matrix (Idx m) (Idx m) K) = R⁻¹ * tEF M := by
    rw [hmat, tEF_blk3]; simp [hRgi]
  have e4 : tAA (h₁ : Matrix (Idx m) (Idx m) K) = tAA M := by
    rw [hmat, tAA_blk3]; simp
  have e5 : tAF (h₁ : Matrix (Idx m) (Idx m) K) = tAF M := by
    rw [hmat, tAF_blk3]; simp
  have e6 : tFE (h₁ : Matrix (Idx m) (Idx m) K) = Rᵀ * tFE M := by
    rw [hmat, tFE_blk3]; simp [invT, hRgi, hRg]
  obtain ⟨hprod, hi0⟩ := cell_core_explicit b c h₁ hI₁ e1 (by
    rw [e4, e2, e3, hpiv, Matrix.mul_assoc])
  rw [e2, e3, e3', e5, e6] at hprod
  rw [e2, e6] at hi0
  have hHM : M = (lev Rg : Matrix (Idx m) (Idx m) K) * (h₁ : Matrix (Idx m) (Idx m) K) := by
    have : H = lev Rg * h₁ := by rw [hh₁, lev_inv']; group
    rw [hM, this]; rfl
  have hlev : (lev Rg : Matrix (Idx m) (Idx m) K) = levMat R (R⁻¹)ᵀ := by
    show levMat (Rg : Matrix _ _ K) (((Rg⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))ᵀ = _
    rw [hRg, hRgi]
  refine ⟨tAE M * R⁻¹, tFE M * R⁻¹, R⁻¹ * tEA M, R⁻¹ * tEF M, tAF M - tAE M * (R⁻¹ * tEF M), ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · conv_lhs => rw [hHM, hlev, hprod, ← Matrix.mul_assoc, levMat_mul_umM R hRR hRR' b c]
    have : (R⁻¹)ᵀ * (Rᵀ * tFE M) * R⁻¹ = tFE M * R⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hRR]
      simp
    rw [this]
  · intro x
    have h := hi0 (R⁻¹ *ᵥ x)
    have e1 : (R⁻¹ *ᵥ x) ⬝ᵥ ((Rᵀ * tFE M) *ᵥ (R⁻¹ *ᵥ x)) = x ⬝ᵥ ((tFE M * R⁻¹) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have e2 : tAE M *ᵥ (R⁻¹ *ᵥ x) = (tAE M * R⁻¹) *ᵥ x := by rw [Matrix.mulVec_mulVec]
    rw [e1, e2] at h
    exact h

end CFSG.LeanEval.Ore.OmegaMinus
