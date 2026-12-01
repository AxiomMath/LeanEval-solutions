module

public import LeanEval.Ore.Lie.POmegaPlus.Two.SL2

/-!
# The frame lemma for `Ω⁺₄(K)` (self-contained)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem omega_two_le_Nsub : StatedOmega (StatedQuadPlus 2 K) ≤ Nsub := by
  rw [statedOmega_eq, Subgroup.commutator_le]
  intro x hx y hy
  exact comm_mem_Nsub x y hx hy

/-- Acting by scalars gives a scalar element. -/
theorem mem_statedScalars_of_acts {g : GL (Fin 2 ⊕ Fin 2) K} {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : Acts (g : Matrix _ _ K) (α • 1) (β • 1) false) : g ∈ StatedScalars (Fin 2 ⊕ Fin 2) K := by
  refine ⟨Units.mk0 (α * β) (mul_ne_zero hα hβ), Units.ext (Matrix.ext_of_mulVec_single fun k => ?_)⟩
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0]
  have := h (Pi.single k 1)
  simp only [trB, Bool.false_eq_true, if_false, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ofM_smul, ofM_toM] at this
  rw [this]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, mul_comm]

/-- If `M` acts by `(a₁, b₁)` with `a₁₁₁ = 1`, `det b₁ = 1`, then the bottom-right block is
`adj b₁`: good as soon as `b₁` is non-scalar or `1`. -/
theorem finish_frame {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K} {a₁ b₁ : Matrix (Fin 2) (Fin 2) K}
    (h : Acts M a₁ b₁ false) (h11 : a₁ 1 1 = 1) (hb : b₁.det = 1)
    (hn : b₁ = 1 ∨ ∀ α : K, b₁ ≠ α • 1) :
    (toBlocks₂₂ M).det = 1 ∧ (toBlocks₂₂ M = 1 ∨ ∀ α : K, toBlocks₂₂ M ≠ α • 1) := by
  rw [toBlocks₂₂_of_acts h, h11, one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two] at hb ⊢
    simp [Matrix.adjugate_fin_two]; linear_combination hb
  · by_cases hs : ∃ α : K, b₁.adjugate = α • 1
    · obtain ⟨α, hα⟩ := hs
      have hb' : b₁ = α • 1 := by
        have := congrArg Matrix.adjugate hα
        rw [Matrix.adjugate_adjugate _ (by simp)] at this
        simpa [Matrix.adjugate_smul] using this
      rcases hn with h1 | h1
      · left; rw [h1]; simp
      · exact absurd hb' (h1 α)
    · right; intro α hα; exact hs ⟨α, hα⟩

theorem acts_neg {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K} {a b : Matrix (Fin 2) (Fin 2) K}
    (h : Acts M a b false) : Acts M (-a) (-b) false := by
  intro v; rw [h v]; simp [trB]

/-- Conjugating the action by `leftGL p`. -/
theorem acts_conj (g : GL (Fin 2 ⊕ Fin 2) K) {a b : Matrix (Fin 2) (Fin 2) K}
    (hg : Acts (g : Matrix _ _ K) a b false) (p : Matrix (Fin 2) (Fin 2) K) (hp : p.det = 1) :
    Acts (((leftGL p hp * g * (leftGL p hp)⁻¹ : GL (Fin 2 ⊕ Fin 2) K)) : Matrix _ _ K)
      (p * a * p⁻¹) b false := by
  have hc := leftGL_acts p hp
  have hci := Acts.inv hc (by rw [hp]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
  have := (hc.mul hg).mul hci
  simp only [Units.val_mul] 
  simpa [Matrix.mul_assoc] using this

theorem omegaPlus_frame_two (g : GL (Fin 2 ⊕ Fin 2) K) (hg : g ∈ StatedOmega (StatedQuadPlus 2 K))
    (hgZ : g ∉ StatedScalars (Fin 2 ⊕ Fin 2) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus 2 K),
      (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin 2 ⊕ Fin 2) K)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)).det = 1 ∧
      (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin 2 ⊕ Fin 2) K)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) = 1 ∨
        ∀ a : K, toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin 2 ⊕ Fin 2) K)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) ≠ a • 1) := by
  obtain ⟨a, b, ha, hb, hact⟩ := omega_two_le_Nsub hg
  by_cases hsa : ∃ α : K, a = α • 1
  · -- `a` scalar: use the representation `(1, αb)`
    obtain ⟨α, rfl⟩ := hsa
    have hα2 : α * α = 1 := by
      rw [Matrix.det_smul] at ha; simpa [Fintype.card_fin, sq] using ha
    have hα : α ≠ 0 := by rintro rfl; simp at hα2
    have hact' : Acts (g : Matrix _ _ K) 1 (α • b) false := by
      intro v; rw [hact v]; simp [trB, Matrix.smul_mul, Matrix.mul_smul]
    have hbd : (α • b).det = 1 := by
      have : (α • b).det = α ^ 2 * b.det := by simp [Matrix.det_smul]
      rw [this, hb, mul_one, sq, hα2]
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    refine finish_frame hact' (by simp) hbd (Or.inr ?_)
    intro β hβ
    apply hgZ
    have hβ0 : β ≠ 0 := by
      rintro rfl; rw [zero_smul] at hβ
      have := congrArg Matrix.det hβ
      rw [hbd] at this; simp at this
    refine mem_statedScalars_of_acts (α := 1) (β := β) one_ne_zero hβ0 ?_
    intro v; rw [hact' v, hβ]; simp [trB]
  · have key : ∃ a₁ b₁ : Matrix (Fin 2) (Fin 2) K, a₁.det = 1 ∧ b₁.det = 1 ∧
        (¬∃ α : K, a₁ = α • 1) ∧ (b₁ = 1 ∨ ∀ α : K, b₁ ≠ α • 1) ∧
        Acts (g : Matrix _ _ K) a₁ b₁ false := by
      by_cases hbm : b = (-1 : K) • 1
      · refine ⟨-a, -b, ?_, ?_, ?_, Or.inl ?_, acts_neg hact⟩
        · rw [Matrix.det_neg]; simpa [Fintype.card_fin] using ha
        · rw [Matrix.det_neg]; simpa [Fintype.card_fin] using hb
        · rintro ⟨α, hα⟩
          exact hsa ⟨-α, by rw [neg_smul, ← hα, neg_neg]⟩
        · rw [hbm]; simp
      · refine ⟨a, b, ha, hb, hsa, ?_, hact⟩
        by_cases hbs : ∃ β : K, b = β • 1
        · obtain ⟨β, rfl⟩ := hbs
          have hβ2 : β * β = 1 := by
            rw [Matrix.det_smul] at hb; simpa [Fintype.card_fin, sq] using hb
          rcases mul_self_eq_one_iff.1 hβ2 with h1 | h1
          · left; rw [h1]; simp
          · exact absurd (by rw [h1]) hbm
        · right; intro β hβ; exact hbs ⟨β, hβ⟩
    obtain ⟨a₁, b₁, ha₁, hb₁, hsa₁, hn, hact₁⟩ := key
    obtain ⟨p, hp, hp11⟩ := exists_conj_entry_one a₁ hsa₁
    refine ⟨leftGL p hp, leftGL_mem p hp, ?_⟩
    exact finish_frame (acts_conj g hact₁ p hp) hp11 hb₁ hn

end CFSG.LeanEval.Ore
