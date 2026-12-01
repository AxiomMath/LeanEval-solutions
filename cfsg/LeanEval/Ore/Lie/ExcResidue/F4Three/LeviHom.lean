module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.TwoHom
public import LeanEval.Ore.Lie.ExcResidue.F4Three.GL2Ext
public import LeanEval.Ore.Lie.ExcResidue.PathHomNorm

/-!
# `F4(3)`: the `A₂×A₁` Levi homomorphism from `SL₃(3) × GL₂(3)`

Extends the product hom `SL₃(F₃) × SL₂(F₃) →* ModGL F4 F₃` (see `TwoHom`) to `SL₃(F₃) × GL₂(F₃)` by sending
`diag(1,-1)` to the torus element `tz = h_{α₃}(-1)`.  The lemmas compute the conjugation action of `tz` on
the root elements of the `A₂` and `A₁` parts (`tz_conj_A2`, `tz_conj_A1`), which matches conjugation by
`diag(1,-1)` on `SL₂` (`cD_transvection`), yielding `exists_leviHom_aux`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit

theorem expo_A2 (i k : Fin 3) : Even (∑ j, Tag.F4.cartan 2 j * pathRoot nodeF4A2 i k j) := by
  fin_cases i <;> fin_cases k <;>
    simp [pathRoot, nodeF4A2, Tag.cartan] <;> simp [Fin.sum_univ_four, Pi.single_apply] <;> decide

theorem expo_A1 (i k : Fin 2) (h : i ≠ k) :
    Odd (∑ j, Tag.F4.cartan 2 j * pathRoot nodeF4A1 i k j) := by
  fin_cases i <;> fin_cases k <;> simp at h <;>
    simp [pathRoot, nodeF4A1, Tag.cartan] <;> simp [Fin.sum_univ_four, Pi.single_apply] <;> decide


/-- `z = h_{α3}(-1)`. -/
@[expose] def tz : ModGL Tag.F4 (ZMod 3) := torusElt Tag.F4 (ZMod 3) 2 (-1)

theorem tz_mul_self : tz * tz = 1 := by
  unfold tz
  rw [← torusElt_mul]; simp [torusElt_one]

theorem tz_inv : tz⁻¹ = tz := inv_eq_of_mul_eq_one_right tz_mul_self

theorem tz_conj_pinnedX {α : Fin Tag.F4.rank → ℤ} (hα : IsRoot Tag.F4 α) (c : ZMod 3) :
    tz * pinnedX Tag.F4 (ZMod 3) α c * tz⁻¹ =
      pinnedX Tag.F4 (ZMod 3) α ((((-1 : (ZMod 3)ˣ) ^ (∑ j, Tag.F4.cartan 2 j * α j) : (ZMod 3)ˣ) :
        ZMod 3) * c) :=
  root_torus_conjugation 2 hα (-1) c

theorem tz_conj_A2 {i k : Fin 3} (hik : i ≠ k) (c : ZMod 3) :
    tz * pinnedX Tag.F4 (ZMod 3) (pathRoot nodeF4A2 i k) c * tz⁻¹ =
      pinnedX Tag.F4 (ZMod 3) (pathRoot nodeF4A2 i k) c := by
  rw [tz_conj_pinnedX (pathRoot_isRoot isPath_F4A2 hik), (expo_A2 i k).neg_one_zpow]
  simp

theorem tz_conj_A1 {i k : Fin 2} (hik : i ≠ k) (c : ZMod 3) :
    tz * pinnedX Tag.F4 (ZMod 3) (pathRoot nodeF4A1 i k) c * tz⁻¹ =
      pinnedX Tag.F4 (ZMod 3) (pathRoot nodeF4A1 i k) (-c) := by
  rw [tz_conj_pinnedX (pathRoot_isRoot isPath_F4A1 hik), (expo_A1 i k hik).neg_one_zpow]
  congr 1
  simp


/-- conjugation by `diag(1,-1)` on `SL₂` -/
@[expose] def cD : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  MonoidHom.mk' (fun A => ⟨Dm * (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, by
    rw [Matrix.det_mul, Matrix.det_mul, A.2, Dm_det]; norm_num⟩) (by
    intro A B
    refine Subtype.ext ?_
    show Dm * ((A : Matrix (Fin 2) (Fin 2) (ZMod 3)) * B) * Dm = (Dm * A * Dm) * (Dm * B * Dm)
    simp [Matrix.mul_assoc, Dm_mul_Dm_mul])

theorem cD_coe (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    ((cD A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      Dm * (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm := rfl

theorem cD_transvection (i j : Fin 2) (hij : i ≠ j) (c : ZMod 3) :
    cD (Matrix.SpecialLinearGroup.transvection hij c) = Matrix.SpecialLinearGroup.transvection hij (-c) := by
  rcases (by decide : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine Subtype.ext ?_
    rw [cD_coe]
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [Dm, Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single_apply] <;> rfl


theorem tz_conj_pi2 {ε₂ : Fin 2 → Fin 2 → ℤ}
    {π₂ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* ModGL Tag.F4 (ZMod 3)}
    (h₂ : PathHomSpec nodeF4A1 ε₂ π₂) (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    tz * π₂ A * tz = π₂ (cD A) := by
  have key : (MulAut.conj tz).toMonoidHom.comp π₂ = π₂.comp cD := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 2) (K := ZMod 3)) ?_
    rintro _ ⟨i, j, hij, c, rfl⟩
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
      cD_transvection, h₂.2 i j hij]
    rw [tz_conj_A1 hij]
    congr 1
    exact (mul_neg _ _).symm
  have := DFunLike.congr_fun key A
  simpa [tz_inv] using this

theorem tz_comm_pi1 {ε₁ : Fin 3 → Fin 3 → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) →* ModGL Tag.F4 (ZMod 3)}
    (h₁ : PathHomSpec nodeF4A2 ε₁ π₁) (A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)) :
    tz * π₁ A = π₁ A * tz := by
  have key : (MulAut.conj tz).toMonoidHom.comp π₁ = π₁ := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 3) (K := ZMod 3)) ?_
    rintro _ ⟨i, j, hij, c, rfl⟩
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
      h₁.2 i j hij]
    exact tz_conj_A2 hij _
  have := DFunLike.congr_fun key A
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at this
  exact mul_inv_eq_iff_eq_mul.1 this


/-- Normalisation of the product hom on the simple letters: `t_{i,i+1}(c) ↦ xUnit (node i) c`,
`t_{i+1,i}(c) ↦ yUnit (node i) c` for both factors. -/
@[expose] def NormG1 (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) × Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →*
    ModGL Tag.F4 (ZMod 3)) : Prop :=
  (∀ (i : Fin 2) (c : ZMod 3), ρ (Matrix.SpecialLinearGroup.transvection
      (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c, 1) = xUnit Tag.F4 (ZMod 3) (nodeF4A2 i) c) ∧
  (∀ (i : Fin 2) (c : ZMod 3), ρ (Matrix.SpecialLinearGroup.transvection
      (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c, 1) = yUnit Tag.F4 (ZMod 3) (nodeF4A2 i) c) ∧
  (∀ (i : Fin 1) (c : ZMod 3), ρ (1, Matrix.SpecialLinearGroup.transvection
      (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) = xUnit Tag.F4 (ZMod 3) (nodeF4A1 i) c) ∧
  (∀ (i : Fin 1) (c : ZMod 3), ρ (1, Matrix.SpecialLinearGroup.transvection
      (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) = yUnit Tag.F4 (ZMod 3) (nodeF4A1 i) c)

theorem exists_leviHom_aux : ∃ π : Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) × GL (Fin 2) (ZMod 3) →*
      ModGL Tag.F4 (ZMod 3),
    TwoHomSpec nodeF4A2 nodeF4A1 (π.comp ((MonoidHom.id _).prodMap Matrix.SpecialLinearGroup.toGL)) ∧
    NormG1 (π.comp ((MonoidHom.id _).prodMap Matrix.SpecialLinearGroup.toGL)) ∧
    π (1, Dgl) = tz ∧
    ∀ c, π c ∈ parabolicLevi Tag.F4 (ZMod 3) (pathSet nodeF4A2 ∪ pathSet nodeF4A1) := by
  obtain ⟨ε₁, π₁, h₁, hx₁, hy₁⟩ := path_hom_ct_norm (K := ZMod 3) isPath_F4A2 pathRootsOK_F4A2
    (Or.inl (by decide))
  obtain ⟨ε₂, π₂, h₂, hx₂, hy₂⟩ := path_hom_ct_norm (K := ZMod 3) isPath_F4A1 pathRootsOK_F4A1
    (Or.inl (by decide))
  obtain ⟨f, hfA, hfD, hfg⟩ := exists_gl2_ext π₂ tz tz_mul_self (fun A B hB => by
    have : B = cD A := Subtype.ext hB
    subst this
    exact tz_conj_pi2 h₂ A)
  have hc12 : ∀ A B, Commute (π₁ A) (π₂ B) := fun A B =>
    closure_commute_of_gens (fun x hx y hy => pathGens_commute isPath_F4A2 isPath_F4A1 orth_F4A.1
      orth_F4A.2 pathRoots2OK_F4A hx hy) (path_range_le_closure (by decide) h₁ A)
      (path_range_le_closure (by decide) h₂ B)
  have hcomm : ∀ A g, Commute (π₁ A) (f g) := by
    intro A g
    rcases hfg g with ⟨B, hB⟩ | ⟨B, hB⟩
    · rw [hB]; exact hc12 A B
    · rw [hB]; exact (hc12 A B).mul_right (tz_comm_pi1 h₁ A).symm
  refine ⟨MonoidHom.noncommCoprod π₁ f hcomm, ?_, ?_, ?_, ?_⟩
  · refine ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, fun A₁ A₂ => ?_⟩
    simp [MonoidHom.noncommCoprod_apply, hfA]
  · refine ⟨fun i c => ?_, fun i c => ?_, fun i c => ?_, fun i c => ?_⟩
    · simp [MonoidHom.noncommCoprod_apply, hx₁]
    · simp [MonoidHom.noncommCoprod_apply, hy₁]
    · simp [MonoidHom.noncommCoprod_apply, hfA, hx₂]
    · simp [MonoidHom.noncommCoprod_apply, hfA, hy₂]
  · simp [MonoidHom.noncommCoprod_apply, hfD]
  · rintro ⟨A, g⟩
    rw [MonoidHom.noncommCoprod_apply]
    refine mul_mem (parabolicLevi_mono Set.subset_union_left (path_hom_mem_levi isPath_F4A2 h₁ A)) ?_
    have htz : tz ∈ parabolicLevi Tag.F4 (ZMod 3) (pathSet nodeF4A2 ∪ pathSet nodeF4A1) :=
      torusGroup_le_parabolicLevi _ (torusElt_mem_torusGroup 2 _)
    have hp2 : ∀ B, π₂ B ∈ parabolicLevi Tag.F4 (ZMod 3) (pathSet nodeF4A2 ∪ pathSet nodeF4A1) := fun B =>
      parabolicLevi_mono Set.subset_union_right (path_hom_mem_levi isPath_F4A1 h₂ B)
    rcases hfg g with ⟨B, hB⟩ | ⟨B, hB⟩
    · rw [hB]; exact hp2 B
    · rw [hB]; exact mul_mem (hp2 B) htz

end CFSG.LeanEval.Ore.ExcResidue.F4Three
