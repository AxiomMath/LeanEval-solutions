module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Radical

/-!
# The Levi factor: `embGL0` acts on `W` through the smaller matrix
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem emb0_fix_E0 (g : GL (Idx m) K) : act (embGL0 m K g) (E0 m) = E0 m := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  have h : (E0 m : Idx (m + 1) → K) = Pi.single (splitEquiv0 m (.inr 0)) 1 := rfl
  rw [h]
  unfold act
  rw [Matrix.mulVec_single_one, Matrix.col_apply, embGL0_val]
  simp only [blk0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases z with i | a <;>
    simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Pi.single_apply, Matrix.one_apply]

theorem emb0_fix_F0 (g : GL (Idx m) K) : act (embGL0 m K g) (F0 m) = F0 m := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  have h : (F0 m : Idx (m + 1) → K) = Pi.single (splitEquiv0 m (.inr 1)) 1 := rfl
  rw [h]
  unfold act
  rw [Matrix.mulVec_single_one, Matrix.col_apply, embGL0_val]
  simp only [blk0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases z with i | a <;>
    simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Pi.single_apply, Matrix.one_apply]

theorem emb0_mem_isoG (b c : K) {g : GL (Idx m) K} (hg : g ∈ IsoG (Q m K b c)) :
    embGL0 m K g ∈ IsoG (Q (m + 1) K b c) := by
  rw [mem_isoG]
  intro v
  exact blk0_isometry m b c _ hg v

theorem Lev_emb0 (b c : K) {g : GL (Idx m) K} (hg : g ∈ IsoG (Q m K b c)) :
    Lev b c 1 (embGL0 m K g) :=
  ⟨emb0_mem_isoG b c hg, by simp [emb0_fix_E0], by simp [emb0_fix_F0]⟩

theorem Lev_Dt (b c : K) (α : Kˣ) : Lev (m := m) b c α (Dt m K α) :=
  ⟨isoG_of_iso' b c (Dt_mem_iso b c α), by simpa using Dt_E0 α, Dt_F0 α⟩

/-- Restriction of a vector to the old index set. -/
@[expose] def restr (w : Idx (m + 1) → K) : Idx m → K := fun j => w (ι0 m j)

theorem restr_act_emb0 (g : GL (Idx m) K) (w : Idx (m + 1) → K) :
    restr (act (embGL0 m K g) w) = (g : Matrix (Idx m) (Idx m) K) *ᵥ restr w := by
  have key := blk0_mulVec_split m (g : Matrix (Idx m) (Idx m) K) w
  have hv : (fun z => w (splitEquiv0 m z)) =
      Sum.elim (fun x => w (splitFun0 m (.inl x))) (fun j => w (splitFun0 m (.inr j))) := by
    funext z; rcases z with z | z <;> rfl
  funext i
  have := congrFun key (.inl i)
  simp only [hv, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, Pi.add_apply, Pi.zero_apply] at this
  unfold restr act
  rw [embGL0_val]
  exact this

theorem eq_zero_of_restr (w : Idx (m + 1) → K) (hw : IsW w) (h : restr w = 0) : w = 0 := by
  funext p
  obtain ⟨z, rfl⟩ := (splitEquiv0 m).surjective p
  rcases z with i | a
  · have := congrFun h i
    exact this
  · fin_cases a
    · exact hw.1
    · exact hw.2

/-- `a` has no nonzero eigenvector with eigenvalue `ν`. -/
@[expose] def NoEig (a : Matrix (Idx m) (Idx m) K) (ν : K) : Prop :=
  ∀ v : Idx m → K, v ≠ 0 → a *ᵥ v ≠ ν • v

theorem emb0_reg {g : GL (Idx m) K} (b c : K) (s : K) (hs : s ≠ 0)
    (hne : NoEig (g : Matrix (Idx m) (Idx m) K) s⁻¹) {w : Idx (m + 1) → K} (hw : IsW w) (hw0 : w ≠ 0) :
    s • act (embGL0 m K g) w ≠ w := by
  intro h
  have h1 := congrArg restr h
  have hr : restr (s • act (embGL0 m K g) w) = s • restr (act (embGL0 m K g) w) := rfl
  rw [hr, restr_act_emb0] at h1
  have hv : restr w ≠ 0 := fun h0 => hw0 (eq_zero_of_restr w hw h0)
  apply hne (restr w) hv
  have : (g : Matrix (Idx m) (Idx m) K) *ᵥ restr w = s⁻¹ • (s • ((g : Matrix (Idx m) (Idx m) K) *ᵥ restr w)) := by
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [this, h1]

end CFSG.LeanEval.Ore.OmegaMinus
