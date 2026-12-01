module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFlip
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelOK

/-!
# SU₆ Siegel cell: the upper/lower stages of the det bit (S3/S4)

`GoodConj σ A`: some unitary conjugate has an invertible, `OKcore` Siegel block.
`upper_stage`, `lower_stage`: from `GoodFlip σ` and a nonzero `blkC` / `blkB`, `A` is `GoodConj`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

/-- Some unitary conjugate has an invertible, admissible `A`-block. -/
@[expose] def GoodConj (σ : K →+* K) (A : GL (Fin 6) K) : Prop :=
  ∃ c ∈ Un σ 6, IsUnit (blkA ((c * A * c⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)) ∧
    OKcore (blkA ((c * A * c⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K))

theorem GoodConj.of_conj {A : GL (Fin 6) K} {c₁ : GL (Fin 6) K} (hc₁ : c₁ ∈ Un σ 6)
    (h : GoodConj σ (c₁ * A * c₁⁻¹)) : GoodConj σ A := by
  obtain ⟨c, hc, hu, hok⟩ := h
  refine ⟨c * c₁, (Un σ 6).mul_mem hc hc₁, ?_⟩
  have : c * c₁ * A * (c * c₁)⁻¹ = c * (c₁ * A * c₁⁻¹) * c⁻¹ := by group
  rw [this]; exact ⟨hu, hok⟩

theorem GoodConj.of_okcore {A : GL (Fin 6) K} (hok : OKcore (blkA (A : Matrix (Fin 6) (Fin 6) K))) :
    GoodConj σ A :=
  ⟨1, (Un σ 6).one_mem, by simpa using ⟨isUnit_of_det_one hok.1, hok⟩⟩

theorem J3_conj_ne_zero {S : Matrix (Fin 3) (Fin 3) K} (hS : S ≠ 0) : J3 * S * J3 ≠ 0 := by
  intro h
  apply hS
  have : J3 * (J3 * S * J3) * J3 = S := by
    simp only [← Matrix.mul_assoc, J3_mul_self, Matrix.one_mul]
    simp [Matrix.mul_assoc, J3_mul_self]
  rw [h] at this; simpa using this.symm

/-- First flip: some upper conjugate has `blkA` of determinant `1`, and `blkC` is unchanged. -/
theorem upper_step1 (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6) (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K)))
    (hC : blkC (A : Matrix (Fin 6) (Fin 6) K) ≠ 0) :
    ∃ c₁ ∈ Un σ 6, c₁ * A * c₁⁻¹ ∈ SUn σ 6 ∧
      blkC ((c₁ * A * c₁⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) ≠ 0 ∧
      (blkA ((c₁ * A * c₁⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)).det = 1 := by
  obtain ⟨S₁, hS₁, hCeq, hfl⟩ := upper_flip hσσ hA.1 ha
  have hdet : σ (blkA (A : Matrix (Fin 6) (Fin 6) K)).det = (blkA (A : Matrix (Fin 6) (Fin 6) K)).det :=
    blkA_det_fixed σ hσσ hA ha
  have hdne : (blkA (A : Matrix (Fin 6) (Fin 6) K)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 ha).ne_zero
  have hS0 : S₁ ≠ 0 := by
    rintro rfl; apply hC; rw [hCeq]; simp
  obtain ⟨T₁, hT₁, hdT⟩ := exists_herm_det σ hσσ hN hS₁ hS0
    (l := (blkA (A : Matrix (Fin 6) (Fin 6) K)).det⁻¹) (by rw [map_inv₀, hdet])
  obtain ⟨hmem, hA1, hC1⟩ := hfl T₁ hT₁
  refine ⟨upperG (J3 * T₁ * J3), upperG_mem_Un σ (herm_J3_conj hσσ hT₁),
    Un_normalizes_SUn σ 6 (upperG_mem_Un σ (herm_J3_conj hσσ hT₁)) hA, ?_, ?_⟩
  · rw [hC1]; exact hC
  · rw [hA1, Matrix.det_mul]
    have : (1 + T₁ * S₁).det = (blkA (A : Matrix (Fin 6) (Fin 6) K)).det⁻¹ := hdT
    rw [this]; field_simp

/-- **Upper stage.** If `blkC A ≠ 0` (and `blkA` is invertible), some unitary conjugate is good. -/
theorem upper_stage (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    (hGF : GoodFlip σ) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K)))
    (hC : blkC (A : Matrix (Fin 6) (Fin 6) K) ≠ 0) : GoodConj σ A := by
  obtain ⟨c₁, hc₁, hA₁, hC₁, hd₁⟩ := upper_step1 hσσ hN hA ha hC
  refine GoodConj.of_conj hc₁ ?_
  set A₁ := c₁ * A * c₁⁻¹ with hA₁def
  have ha₁ : IsUnit (blkA (A₁ : Matrix (Fin 6) (Fin 6) K)) := isUnit_of_det_one hd₁
  obtain ⟨S₁', hS₁', hCeq, hfl⟩ := upper_flip hσσ hA₁.1 ha₁
  have hS0 : S₁' ≠ 0 := by
    rintro rfl; apply hC₁; rw [hCeq]; simp
  obtain ⟨T₂, hT₂, hd2, hok⟩ := hGF hS₁' hS0 hd₁
  obtain ⟨hmem, hA2, -⟩ := hfl T₂ hT₂
  refine GoodConj.of_conj (upperG_mem_Un σ (herm_J3_conj hσσ hT₂)) (GoodConj.of_okcore ?_)
  rw [hA2]; exact hok

/-- First lower flip. -/
theorem lower_step1 (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6) (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K)))
    (hB : blkB (A : Matrix (Fin 6) (Fin 6) K) ≠ 0) :
    ∃ c₁ ∈ Un σ 6, c₁ * A * c₁⁻¹ ∈ SUn σ 6 ∧
      blkB ((c₁ * A * c₁⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) ≠ 0 ∧
      (blkA ((c₁ * A * c₁⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)).det = 1 := by
  obtain ⟨S₂, hS₂, hBeq, hfl⟩ := lower_flip hσσ hA.1 ha
  have hdet : σ (blkA (A : Matrix (Fin 6) (Fin 6) K)).det = (blkA (A : Matrix (Fin 6) (Fin 6) K)).det :=
    blkA_det_fixed σ hσσ hA ha
  have hdne : (blkA (A : Matrix (Fin 6) (Fin 6) K)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 ha).ne_zero
  have hS0 : S₂ ≠ 0 := by
    rintro rfl; apply hB; rw [hBeq]; simp
  have hS' : HermM σ (J3 * S₂ * J3) := herm_J3_conj hσσ hS₂
  obtain ⟨T₁, hT₁, hdT⟩ := exists_herm_det σ hσσ hN hS' (J3_conj_ne_zero hS0)
    (l := (blkA (A : Matrix (Fin 6) (Fin 6) K)).det⁻¹) (by rw [map_inv₀, hdet])
  obtain ⟨hmem, hA1, hB1⟩ := hfl T₁ hT₁
  refine ⟨lowerG T₁, lowerG_mem_Un σ hT₁, Un_normalizes_SUn σ 6 (lowerG_mem_Un σ hT₁) hA, ?_, ?_⟩
  · rw [hB1]; exact hB
  · rw [hA1, Matrix.det_mul, Matrix.det_one_add_mul_comm, hdT]; field_simp

/-- **Lower stage.** If `blkB A ≠ 0` (and `blkA` is invertible), some unitary conjugate is good. -/
theorem lower_stage (hσσ : ∀ x, σ (σ x) = x) (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s)
    (hGF : GoodFlip σ) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K)))
    (hB : blkB (A : Matrix (Fin 6) (Fin 6) K) ≠ 0) : GoodConj σ A := by
  obtain ⟨c₁, hc₁, hA₁, hB₁, hd₁⟩ := lower_step1 hσσ hN hA ha hB
  refine GoodConj.of_conj hc₁ ?_
  set A₁ := c₁ * A * c₁⁻¹ with hA₁def
  have ha₁ : IsUnit (blkA (A₁ : Matrix (Fin 6) (Fin 6) K)) := isUnit_of_det_one hd₁
  obtain ⟨S₂', hS₂', hBeq, hfl⟩ := lower_flip hσσ hA₁.1 ha₁
  have hS0 : S₂' ≠ 0 := by
    rintro rfl; apply hB₁; rw [hBeq]; simp
  have hS'' : HermM σ (J3 * S₂' * J3) := herm_J3_conj hσσ hS₂'
  -- apply `GoodFlip` to the adjoint of the core
  have hdad : (adjN σ (blkA (A₁ : Matrix (Fin 6) (Fin 6) K))).det = 1 := by
    rw [det_adjN, hd₁, map_one]
  obtain ⟨T₂, hT₂, hd2, hok⟩ := hGF hS'' (J3_conj_ne_zero hS0) hdad
  obtain ⟨hmem, hA2, -⟩ := hfl T₂ hT₂
  refine GoodConj.of_conj (lowerG_mem_Un σ hT₂) (GoodConj.of_okcore ?_)
  rw [hA2]
  have hadj : adjN σ (blkA (A₁ : Matrix (Fin 6) (Fin 6) K) * (1 + (J3 * S₂' * J3) * T₂)) =
      (1 + T₂ * (J3 * S₂' * J3)) * adjN σ (blkA (A₁ : Matrix (Fin 6) (Fin 6) K)) := by
    rw [adjN_mul, adjN_add, adjN_one, adjN_mul]
    unfold HermM at hS'' hT₂
    rw [hS'', hT₂]
  rw [← hadj] at hok
  have := OKcore.adj hσσ hok
  rwa [adjN_adjN' hσσ] at this

end CFSG.LeanEval.Ore.SUn
