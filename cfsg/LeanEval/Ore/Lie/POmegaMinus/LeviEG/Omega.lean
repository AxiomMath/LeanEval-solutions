module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Emb
public import LeanEval.Ore.Lie.POmegaMinus.Stable

/-!
# Membership in `Ω`: the embedded Levi factor and both radicals
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.Tri

variable {m : ℕ} {K : Type} [Field K]

theorem dt_ι0 (α : Kˣ) (i : Idx m) : (daOf (dtS m α) (ι0 m i) : K) = 1 := by
  rcases i with i | i | j
  · simp [ι0, splitFun0, daOf, dtS, Function.update_apply, Fin.succ_ne_zero]
  · simp [ι0, splitFun0, daOf, dtS, Function.update_apply, Fin.succ_ne_zero]
  · simp [ι0, splitFun0, daOf]

theorem Dt_comm_emb0 (α : Kˣ) (g : GL (Idx m) K) :
    Dt m K α * embGL0 m K g = embGL0 m K g * Dt m K α := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, embGL0_val]
  unfold Dt
  rw [coe_diagGL]
  ext p q
  rw [diagonal_mul, mul_diagonal]
  obtain ⟨z1, rfl⟩ := (splitEquiv0 m).surjective p
  obtain ⟨z2, rfl⟩ := (splitEquiv0 m).surjective q
  simp only [blk0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases z1 with i | a <;> rcases z2 with j | a'
  · have h1 := dt_ι0 (m := m) (K := K) α i
    have h2 := dt_ι0 (m := m) (K := K) α j
    simp only [splitEquiv0] at h1 h2 ⊢
    simp [Equiv.ofBijective_apply, ι0] at h1 h2 ⊢
    rw [h1, h2]; simp
  · simp [Matrix.fromBlocks_apply₁₂]
  · simp [Matrix.fromBlocks_apply₂₁]
  · by_cases haa : a = a'
    · subst haa; simp
    · simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, haa]

theorem emb0_mem_omega (b c : K) {g : GL (Idx m) K} (hg : g ∈ OmegaM m K b c) :
    embGL0 m K g ∈ OmegaM (m + 1) K b c := by
  have hle : (Iso m K b c).map (embGL0 m K) ≤ Iso (m + 1) K b c := by
    rw [Subgroup.map_le_iff_le_comap]
    intro A hA
    exact iso_of_isoG' b c (emb0_mem_isoG b c (isoG_of_iso' b c hA))
  have : (OmegaM m K b c).map (embGL0 m K) ≤ OmegaM (m + 1) K b c := by
    rw [omega_eq, omega_eq, Subgroup.map_commutator]
    exact Subgroup.commutator_mono hle hle
  exact this ⟨g, hg, rfl⟩

theorem zup_mem_iso (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) :
    zup b c w hw ∈ Iso (m + 1) K b c :=
  iso_of_isoG' b c (eichGL_mem_iso b c _ _ _ _)

theorem zlow_mem_iso (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) :
    zlow b c w hw ∈ Iso (m + 1) K b c :=
  iso_of_isoG' b c (eichGL_mem_iso b c _ _ _ _)

/-- Every `zup` lies in `Ω`, provided `K` has an element `≠ 0, 1`. -/
theorem zup_mem_omega (b c : K) (β : Kˣ) (hβ : β ≠ 1) {w : Idx (m + 1) → K} (hw : IsW w) :
    zup b c w hw ∈ OmegaM (m + 1) K b c := by
  have hne : ((β : K) - 1) ≠ 0 := by
    intro h; apply hβ; ext; simpa [sub_eq_zero] using h
  set w' : Idx (m + 1) → K := ((β : K) - 1)⁻¹ • w with hw'def
  have hw' : IsW w' := hw.smul _
  have hL := Lev_Dt (m := m) b c β
  have h1 := Lev_conj_zup hL hw'
  have e : zup b c w hw = Dt m K β * zup b c w' hw' * (Dt m K β)⁻¹ * (zup b c w' hw')⁻¹ := by
    rw [h1]
    have hinv : (zup b c w' hw')⁻¹ = zup b c (-w') hw'.neg := zup_inv b c w' hw' hw'.neg
    rw [hinv, zup_mul]
    apply zup_congr
    have : w = ((β : K) - 1) • w' := by
      rw [hw'def, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [Dt_fix β w' hw']
    conv_lhs => rw [this]
    module
  rw [e, omega_eq]
  exact Subgroup.commutator_mem_commutator (iso_of_isoG' b c hL.1) (zup_mem_iso b c hw')

theorem zlow_mem_omega (b c : K) (β : Kˣ) (hβ : β ≠ 1) {w : Idx (m + 1) → K} (hw : IsW w) :
    zlow b c w hw ∈ OmegaM (m + 1) K b c := by
  have hne : (((β⁻¹ : Kˣ) : K) - 1) ≠ 0 := by
    intro h; apply hβ
    have : β⁻¹ = 1 := by ext; simpa [sub_eq_zero] using h
    simpa using this
  set w' : Idx (m + 1) → K := (((β⁻¹ : Kˣ) : K) - 1)⁻¹ • w with hw'def
  have hw' : IsW w' := hw.smul _
  have hL := Lev_Dt (m := m) b c β
  have h1 := Lev_conj_zlow hL hw'
  have e : zlow b c w hw = Dt m K β * zlow b c w' hw' * (Dt m K β)⁻¹ * (zlow b c w' hw')⁻¹ := by
    rw [h1]
    have hinv : (zlow b c w' hw')⁻¹ = zlow b c (-w') hw'.neg := zlow_inv b c w' hw' hw'.neg
    rw [hinv, zlow_mul]
    apply zlow_congr
    have : w = (((β⁻¹ : Kˣ) : K) - 1) • w' := by
      rw [hw'def, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [Dt_fix β w' hw']
    conv_lhs => rw [this]
    module
  rw [e, omega_eq]
  exact Subgroup.commutator_mem_commutator (iso_of_isoG' b c hL.1) (zlow_mem_iso b c hw')

theorem Rup_le_omega (b c : K) (β : Kˣ) (hβ : β ≠ 1) : Rup m b c ≤ OmegaM (m + 1) K b c := by
  rintro _ ⟨w, hw, rfl⟩
  exact zup_mem_omega b c β hβ hw

theorem Rlow_le_omega (b c : K) (β : Kˣ) (hβ : β ≠ 1) : Rlow m b c ≤ OmegaM (m + 1) K b c := by
  rintro _ ⟨w, hw, rfl⟩
  exact zlow_mem_omega b c β hβ hw

end CFSG.LeanEval.Ore.OmegaMinus
