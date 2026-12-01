module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelPivot
public import LeanEval.Ore.Lie.POmegaPlus.SiegelAssembly

/-!
# Siegel big cell for `O⁺_{2n}`
* `block_facts`: for an isometry `g = [[A,B],[C,D]]`, `Aᵀ C` is alternating and `[A;C]` is injective.
* `cell_decomp`: an isometry with invertible top-left block is `low(T) · Lev(P) · up(U)`.
* `bigcell_of_even_rank`: if `rank C` is even, some `up(S)`-conjugate lies in the big cell.
(`omega_rankC_even`, family parity of `Ω`, is proved in `ParityIndex.lean`.)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `P - 1` has rank one (e.g. `P` is a transvection). -/
@[expose] def IsRankOneUp {n : ℕ} {K : Type} [Field K] (P : GL (Fin n) K) : Prop :=
  ∃ u v : Fin n → K, vecMulVec u v = (P : Matrix (Fin n) (Fin n) K) - 1

theorem block_facts (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    Alt ((toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ *
        toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) ∧
    ∀ x, toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ x = 0 →
      toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ x = 0 → x = 0 := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  have hMb : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
    (fromBlocks_toBlocks M).symm
  have hiso := (mem_isoGrp_iff (StatedQuadPlus n K) g).1 hg
  have hiso' : ∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K
      ((fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M)) *ᵥ v) =
      StatedQuadPlus n K v := by
    intro v; rw [← hMb]; exact hiso v
  have h := (iso_fromBlocks_iff _ _ _ _).1 hiso'
  constructor
  · intro y
    have := h y 0
    simp only [Matrix.mulVec_zero, add_zero, dotProduct_zero] at this
    rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct']
    exact this
  · intro x h1 h2
    have hv : M *ᵥ Sum.elim x 0 = 0 := by
      rw [hMb, fromBlocks_mulVec]
      simp [h1, h2]
    have h0 : Sum.elim x (0 : Fin n → K) = 0 := by
      have := congrArg (fun v => (((g⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v) hv
      simpa [Matrix.mulVec_mulVec, hM] using this
    funext i
    have := congrFun h0 (Sum.inl i)
    simpa using this



theorem conj_up_blocks (g : GL (Fin n ⊕ Fin n) K) (S : Matrix (Fin n) (Fin n) K) :
    toBlocks₁₁ ((upGL S * g * (upGL S)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        S * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ∧
    toBlocks₂₁ ((upGL S * g * (upGL S)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  have hMb : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
    (fromBlocks_toBlocks M).symm
  have e : ((upGL S * g * (upGL S)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks 1 S 0 1 * M * fromBlocks 1 (-S) 0 1 := by
    rw [upGL_inv]; rfl
  rw [e]
  conv_lhs => rw [hMb]
  conv_rhs => rw [hMb]
  simp [fromBlocks_multiply]



theorem cell_decomp (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (hdet : (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det ≠ 0) :
    ∃ P : GL (Fin n) K, ∃ B C : Matrix (Fin n) (Fin n) K, Alt B ∧ Alt C ∧
      g = lowGL C * levGL P * upGL B ∧
      (P : Matrix (Fin n) (Fin n) K) = (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))⁻¹ᵀ := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  set A := toBlocks₁₁ M with hA
  set B := toBlocks₁₂ M with hB
  set C := toBlocks₂₁ M with hC
  set D := toBlocks₂₂ M with hD
  have hMb : M = fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  obtain ⟨hAC, -⟩ := block_facts g hg
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  -- T = C A⁻¹ is alternating
  have hT : Alt (C * A⁻¹) := by
    have := hAC.conj A⁻¹
    have e : (A⁻¹)ᵀ * (Aᵀ * C) * A⁻¹ = C * A⁻¹ := by
      calc (A⁻¹)ᵀ * (Aᵀ * C) * A⁻¹ = ((A * A⁻¹)ᵀ) * C * A⁻¹ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = C * A⁻¹ := by rw [hAAi]; simp
    rwa [e] at this
  set T := C * A⁻¹ with hTdef
  -- h = low(-T) * g
  set h : GL (Fin n ⊕ Fin n) K := lowGL (-T) * g with hh
  have hhiso : h ∈ isoGrp (StatedQuadPlus n K) :=
    (isoGrp (StatedQuadPlus n K)).mul_mem (isoGrp_lowGL hT.neg') hg
  have hhM : (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks A B 0 (D - T * B) := by
    rw [hh, Units.val_mul, lowGL_val, ← hM, hMb, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul]
    congr 1
    · rw [hTdef, Matrix.mul_assoc, hAiA]; simp
    · abel
  set D' := D - T * B with hD'
  have hrel := (iso_fromBlocks_iff A B 0 D').1 (by
    intro v
    have := (mem_isoGrp_iff (StatedQuadPlus n K) h).1 hhiso v
    rwa [hhM] at this)
  have hcross : Aᵀ * D' = 1 := by
    have : Aᵀ * D' - 1 = 0 := by
      apply eq_zero_of_dot
      intro x y
      have h1 := hrel x y
      have h2 := hrel 0 y
      simp only [Matrix.mulVec_zero, add_zero, zero_add, Matrix.zero_mulVec, dotProduct_zero,
        zero_dotProduct] at h1 h2
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct']
      rw [add_dotProduct] at h1
      linear_combination h1 - h2
    exact sub_eq_zero.mp this
  have hD'eq : D' = (Aᵀ)⁻¹ := by
    have hAtdet : IsUnit (Aᵀ).det := by rw [Matrix.det_transpose]; exact hAdet
    calc D' = (Aᵀ)⁻¹ * (Aᵀ * D') := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAtdet, Matrix.one_mul]
      _ = (Aᵀ)⁻¹ := by rw [hcross, Matrix.mul_one]
  -- U = A⁻¹ B is alternating
  have hBD : Alt (Bᵀ * D') := by
    intro y
    have h2 := hrel 0 y
    simp only [Matrix.mulVec_zero, add_zero, zero_add, Matrix.zero_mulVec, dotProduct_zero,
      zero_dotProduct] at h2
    rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct']
    simpa using h2
  have hU : Alt (A⁻¹ * B) := by
    have e : Bᵀ * D' = (A⁻¹ * B)ᵀ := by
      rw [hD'eq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    rw [e] at hBD
    have h3 := hBD.transpose_eq_neg
    rw [Matrix.transpose_transpose] at h3
    have : A⁻¹ * B = -(A⁻¹ * B)ᵀ := h3
    rw [this]; exact hBD.neg'
  -- the Levi element
  have hAtdet : IsUnit (Aᵀ).det := by rw [Matrix.det_transpose]; exact hAdet
  let Pinv : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero Aᵀ hAtdet.ne_zero
  have hPinv1 : (Pinv : Matrix (Fin n) (Fin n) K) = Aᵀ := rfl
  have hPinvinv : ((Pinv⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (Aᵀ)⁻¹ := by
    rw [Matrix.coe_units_inv, hPinv1]
  have hlev : ((levGL (Pinv⁻¹) : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks A 0 0 D' := by
    rw [levGL_val, inv_inv, hPinv1, Matrix.transpose_transpose, hPinvinv, hD'eq]
  refine ⟨Pinv⁻¹, A⁻¹ * B, T, hU, hT, ?_, ?_⟩
  · have e1 : g = lowGL T * h := by
      rw [hh, ← mul_assoc, lowGL_mul, add_neg_cancel, lowGL_zero, one_mul]
    have e2 : h = levGL (Pinv⁻¹) * upGL (A⁻¹ * B) := by
      ext1
      rw [hhM, Units.val_mul, hlev, upGL_val, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hAAi, Matrix.one_mul]
      rw [← Matrix.mul_assoc, hAAi, Matrix.one_mul]
    rw [e1, e2, mul_assoc]
  · rw [hPinvinv, Matrix.transpose_nonsing_inv]



/-- **Big cell** (parity form): an isometry whose lower-left block has even rank is `up(S)`-conjugate into
`low · Lev · up`. -/
theorem bigcell_of_even_rank (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (heven : Even (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank) :
    ∃ S : Matrix (Fin n) (Fin n) K, Alt S ∧ ∃ P : GL (Fin n) K, ∃ B C : Matrix (Fin n) (Fin n) K,
      Alt B ∧ Alt C ∧ upGL S * g * (upGL S)⁻¹ = lowGL C * levGL P * upGL B ∧
      (P : Matrix (Fin n) (Fin n) K) =
        (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
          S * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))⁻¹ᵀ := by
  obtain ⟨hAC, hinj⟩ := block_facts g hg
  obtain ⟨S, hS, hdet, -⟩ := pivot_lemma _ _ hAC hinj heven
  have hgS : upGL S * g * (upGL S)⁻¹ ∈ isoGrp (StatedQuadPlus n K) := by
    refine (isoGrp (StatedQuadPlus n K)).mul_mem ((isoGrp (StatedQuadPlus n K)).mul_mem
      (isoGrp_upGL hS) hg) ((isoGrp (StatedQuadPlus n K)).inv_mem (isoGrp_upGL hS))
  have hb := (conj_up_blocks g S).1
  obtain ⟨P, B, C, hB, hC, he, hP⟩ := cell_decomp _ hgS (by rw [hb]; exact hdet)
  exact ⟨S, hS, P, B, C, hB, hC, he, by rw [hP, hb]⟩



/-- **Big cell with prescribed determinant** (given that the relevant determinants are squares: automatic in characteristic 2, spinor norm in general): if `rank C` is even and positive, some
`up(S)`-conjugate is in the big cell with Levi part of determinant `1`. -/
theorem bigcell_det_one_of_rank_pos [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (hsq : ∀ S : Matrix (Fin n) (Fin n) K, Alt S →
      (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        S * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det ≠ 0 →
      IsSquare (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        S * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det)
    (heven : Even (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank)
    (hpos : 0 < (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K), ∃ P : GL (Fin n) K, ∃ B C : Matrix (Fin n) (Fin n) K,
      Alt B ∧ Alt C ∧ c * g * c⁻¹ = lowGL C * levGL P * upGL B ∧
      (P : Matrix (Fin n) (Fin n) K).det = 1 ∧
      toBlocks₂₁ ((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ 0 := by
  obtain ⟨hAC, hinj⟩ := block_facts g hg
  obtain ⟨S, hS, hdet, hscale⟩ := pivot_lemma _ _ hAC hinj heven
  set δ := (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
      S * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det with hδ
  obtain ⟨lam, hlam⟩ : IsSquare δ⁻¹ := isSquare_inv.mpr (hsq S hS hdet)
  obtain ⟨S₂, hS₂, hdet₂⟩ := hscale hpos lam
  have h1 : (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
      S₂ * toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det = 1 := by
    rw [hdet₂, sq, ← hlam, inv_mul_cancel₀ hdet]
  have hgS : upGL S₂ * g * (upGL S₂)⁻¹ ∈ isoGrp (StatedQuadPlus n K) := by
    refine (isoGrp (StatedQuadPlus n K)).mul_mem ((isoGrp (StatedQuadPlus n K)).mul_mem
      (isoGrp_upGL hS₂) hg) ((isoGrp (StatedQuadPlus n K)).inv_mem (isoGrp_upGL hS₂))
  have hb := (conj_up_blocks g S₂).1
  obtain ⟨P, B, C, hB, hC, he, hP⟩ := cell_decomp _ hgS (by rw [hb, h1]; exact one_ne_zero)
  refine ⟨upGL S₂, isoGrp_upGL hS₂, P, B, C, hB, hC, he, ?_, ?_⟩
  · rw [hP, hb, Matrix.det_transpose, Matrix.det_nonsing_inv, h1]
    simp
  · rw [(conj_up_blocks g S₂).2]
    intro h0
    have := Matrix.rank_zero (m := Fin n) (n := Fin n) (R := K) ▸ (h0 ▸ hpos)
    exact absurd this (lt_irrefl _)

end CFSG.LeanEval.Ore
