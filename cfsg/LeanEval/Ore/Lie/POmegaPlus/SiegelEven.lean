module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelAssembly
public import LeanEval.Ore.Lie.POmegaPlus.ParityIndex
public import LeanEval.Ore.Lie.POmegaPlus.SiegelGL
public import LeanEval.Ore.Lie.POmegaPlus.SiegelLevSq
public import LeanEval.Ore.Lie.POmegaPlus.SiegelNonscalar
public import LeanEval.Ore.Lie.POmegaPlus.SiegelScalar

/-!
# `PΩ⁺_{2n}(K)`, `K` finite of characteristic 2, `n ≥ 4`: Siegel route

Inputs (sorried): `siegel_R3a_gen` (GL_n layer, owner: ore-o-glcore) and `bigcell_det_one` (determinant
normalisation of the Levi part; plan in the docstring).  Everything else is proved.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- The square-determinant property of the big cell: for `g ∈ Ω` with invertible top-left block `A`,
`det A` is a square (spinor norm of the Levi part).  Automatic in characteristic 2. -/
@[expose] def SQCell (n : ℕ) (K : Type) [Field K] : Prop :=
  ∀ g : GL (Fin n ⊕ Fin n) K, g ∈ StatedOmega (StatedQuadPlus n K) →
    (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det ≠ 0 →
    IsSquare (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det

theorem sqCell_of_char_two (n : ℕ) (K : Type) [Field K] [Finite K] [CharP K 2] : SQCell n K :=
  fun _ _ _ => FiniteField.isSquare_of_char_two (ringChar.eq K 2) _

/-- **Determinant normalisation.**  Every non-scalar `g ∈ Ω` has an `O`-conjugate
`low(C) · Lev(P) · up(B)` with `det P = 1`.  (A non-scalar isometry has a conjugate with `C ≠ 0`
(`exists_conj_rankC_pos`); then `rank C ≥ 2` is even and the *scaled pivot* (`pivot_lemma`) multiplies
`det (A + S C)` by an arbitrary square.) -/
theorem bigcell_det_one (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (hSQ : SQCell n K)
    (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedOmega (StatedQuadPlus n K))
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K), ∃ P : GL (Fin n) K, ∃ B C : Matrix (Fin n) (Fin n) K,
      Alt B ∧ Alt C ∧ c * g * c⁻¹ = lowGL C * levGL P * upGL B ∧
      (P : Matrix (Fin n) (Fin n) K).det = 1 ∧
      toBlocks₂₁ ((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ 0 := by
  obtain ⟨c₁, hc₁, hpos⟩ := exists_conj_rankC_pos hn g (statedOmega_le_isoGrp _ hg) hgZ
  have hg₁ : c₁ * g * c₁⁻¹ ∈ StatedOmega (StatedQuadPlus n K) :=
    conj_mem_statedOmega _ hc₁ hg
  have hsq : ∀ S : Matrix (Fin n) (Fin n) K, Alt S →
      (toBlocks₁₁ ((c₁ * g * c₁⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        S * toBlocks₂₁ ((c₁ * g * c₁⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det ≠ 0 →
      IsSquare (toBlocks₁₁ ((c₁ * g * c₁⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        S * toBlocks₂₁ ((c₁ * g * c₁⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det := by
    intro S hS hdet
    have hgS : upGL S * (c₁ * g * c₁⁻¹) * (upGL S)⁻¹ ∈ StatedOmega (StatedQuadPlus n K) :=
      conj_mem_statedOmega _ (isoGrp_upGL hS) hg₁
    have := hSQ _ hgS (by rw [(conj_up_blocks _ S).1]; exact hdet)
    rwa [(conj_up_blocks _ S).1] at this
  obtain ⟨c₂, hc₂, P, B, C, hB, hC, e, hdet, hne⟩ := bigcell_det_one_of_rank_pos (c₁ * g * c₁⁻¹)
    (statedOmega_le_isoGrp _ hg₁) hsq (omega_rankC_even _ hg₁) hpos
  have hcc : c₂ * c₁ * g * (c₂ * c₁)⁻¹ = c₂ * (c₁ * g * c₁⁻¹) * c₂⁻¹ := by group
  refine ⟨c₂ * c₁, (isoGrp (StatedQuadPlus n K)).mul_mem hc₂ hc₁, P, B, C, hB, hC, ?_, hdet, ?_⟩
  · rw [hcc]; exact e
  · rw [hcc]; exact hne

theorem smul_one_inv_of_mul {n : ℕ} {K : Type} [Field K] (A : Matrix (Fin n) (Fin n) K) (e : K) (he : e ≠ 0)
    (h : A * (e • (1 : Matrix (Fin n) (Fin n) K)) = 1) : A = e⁻¹ • 1 := by
  have : e • A = 1 := by simpa [Matrix.mul_smul] using h
  calc A = e⁻¹ • (e • A) := by rw [smul_smul, inv_mul_cancel₀ he, one_smul]
    _ = e⁻¹ • 1 := by rw [this]

/-- **Big cell with `P = 1` or non-scalar** (and `det P = 1`). -/
theorem bigcell_nonscalar (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (hSQ : SQCell n K)
    (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedOmega (StatedQuadPlus n K))
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K), ∃ P : GL (Fin n) K, ∃ B C : Matrix (Fin n) (Fin n) K,
      Alt B ∧ Alt C ∧ c * g * c⁻¹ = lowGL C * levGL P * upGL B ∧
      (P : Matrix (Fin n) (Fin n) K).det = 1 ∧
      (P = 1 ∨ ∀ d : K, (P : Matrix (Fin n) (Fin n) K) ≠ d • 1) := by
  obtain ⟨c₁, hc₁, P, B, C, hB, hC, e, hdet, hne⟩ := bigcell_det_one n (by omega) K hSQ g hg hgZ
  by_cases hP : P = 1 ∨ ∀ d : K, (P : Matrix (Fin n) (Fin n) K) ≠ d • 1
  · exact ⟨c₁, hc₁, P, B, C, hB, hC, e, hdet, hP⟩
  push Not at hP
  obtain ⟨hP1, d, hd⟩ := hP
  set h : GL (Fin n ⊕ Fin n) K := c₁ * g * c₁⁻¹ with hh
  have hhO : h ∈ isoGrp (StatedQuadPlus n K) := by
    refine (isoGrp (StatedQuadPlus n K)).mul_mem ((isoGrp (StatedQuadPlus n K)).mul_mem hc₁
      (statedOmega_le_isoGrp _ hg)) ((isoGrp (StatedQuadPlus n K)).inv_mem hc₁)
  have hd0 : d ≠ 0 := by
    rintro rfl
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [zero_smul] at hd
    have := hdet
    rw [hd, Matrix.det_zero] at this
    exact zero_ne_one this
  have hdn : d ^ n = 1 := by
    have := congrArg Matrix.det hd
    rw [hdet, Matrix.det_smul, Matrix.det_one] at this
    simpa using this.symm
  -- top-left block of h
  have hPinv : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = d⁻¹ • 1 := by
    have h1 : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (d • 1) = 1 := by
      rw [← hd]; exact Units.inv_mul P
    exact smul_one_inv_of_mul _ d hd0 h1
  have hA : toBlocks₁₁ (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = d⁻¹ • 1 := by
    have : (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        fromBlocks 1 0 C 1 * fromBlocks (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ 0 0 (P : Matrix (Fin n) (Fin n) K) *
          fromBlocks 1 B 0 1 := by
      rw [e]; rfl
    rw [this]
    simp [fromBlocks_multiply, hPinv]
  have hCne : toBlocks₂₁ (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ 0 := hne
  obtain ⟨hAC, -⟩ := block_facts h hhO
  rw [hA] at hAC
  obtain ⟨S₀, hS₀, hdet₂, hns⟩ := escape_scalar (by omega) d⁻¹ (inv_ne_zero hd0)
    (by rw [inv_pow, hdn]; simp) _ hCne hAC
  have hgS : upGL S₀ * h * (upGL S₀)⁻¹ ∈ isoGrp (StatedQuadPlus n K) :=
    (isoGrp (StatedQuadPlus n K)).mul_mem ((isoGrp (StatedQuadPlus n K)).mul_mem
      (isoGrp_upGL hS₀) hhO) ((isoGrp (StatedQuadPlus n K)).inv_mem (isoGrp_upGL hS₀))
  have hb := (conj_up_blocks h S₀).1
  rw [hA] at hb
  obtain ⟨P₂, B₂, C₂, hB₂, hC₂, e₂, hP₂⟩ := cell_decomp _ hgS (by rw [hb, hdet₂]; exact one_ne_zero)
  refine ⟨upGL S₀ * c₁, (isoGrp (StatedQuadPlus n K)).mul_mem (isoGrp_upGL hS₀) hc₁, P₂, B₂, C₂,
    hB₂, hC₂, ?_, ?_, Or.inr ?_⟩
  · rw [show upGL S₀ * c₁ * g * (upGL S₀ * c₁)⁻¹ = upGL S₀ * h * (upGL S₀)⁻¹ by rw [hh]; group]
    exact e₂
  · rw [hP₂, hb, Matrix.det_transpose, Matrix.det_nonsing_inv, hdet₂]; simp
  · intro e' he'
    rw [hP₂, hb] at he'
    set A₂ : Matrix (Fin n) (Fin n) K := d⁻¹ • 1 + S₀ * toBlocks₂₁ (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hA₂
    have hdA₂ : A₂.det = 1 := hdet₂
    have hAinv : A₂⁻¹ = e' • 1 := by
      have := congrArg Matrix.transpose he'
      simpa using this
    have h1 : A₂ * (e' • (1 : Matrix (Fin n) (Fin n) K)) = 1 := by
      rw [← hAinv]; exact Matrix.mul_nonsing_inv _ (by rw [hdA₂]; exact isUnit_one)
    have he0 : e' ≠ 0 := by
      rintro rfl
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have := congrArg Matrix.det h1
      rw [zero_smul, Matrix.mul_zero, Matrix.det_zero, Matrix.det_one] at this
      exact zero_ne_one this
    exact hns e'⁻¹ (smul_one_inv_of_mul _ e' he0 h1)

/-- Conjugating a big-cell element by a Siegel Levi element conjugates the Levi part. -/
theorem lev_conj_cell {n : ℕ} {K : Type} [Field K] (h P : GL (Fin n) K) (B C : Matrix (Fin n) (Fin n) K) :
    levGL h * (lowGL C * levGL P * upGL B) * (levGL h)⁻¹ =
      lowGL (h.1 * C * h.1ᵀ) * levGL (h * P * h⁻¹) *
        upGL (((h⁻¹ : GL (Fin n) K).1)ᵀ * B * (h⁻¹ : GL (Fin n) K).1) := by
  have h1 : levGL h * lowGL C * (levGL h)⁻¹ = lowGL (h.1 * C * h.1ᵀ) := by
    rw [levGL_mul_lowGL]; group
  have h2 : levGL h * upGL B * (levGL h)⁻¹ =
      upGL (((h⁻¹ : GL (Fin n) K).1)ᵀ * B * (h⁻¹ : GL (Fin n) K).1) := by
    rw [levGL_mul_upGL]; group
  have h3 : levGL h * levGL P * (levGL h)⁻¹ = levGL (h * P * h⁻¹) := by
    rw [levGL_mul, levGL_mul, levGL_inv]
  rw [← h1, ← h2, ← h3]; group

theorem siegelDecomp_gen (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (hSQ : SQCell n K) :
    SiegelDecomp n K := by
  intro g hg hgZ
  obtain ⟨c₁, hc₁, P, B, C, hB, hC, e, hdet, hnon⟩ := bigcell_nonscalar n hn K hSQ g hg hgZ
  obtain ⟨h, s, t, hs, hsq, htq, hPe⟩ := siegel_R3a_gen n hn K P hdet hnon
  refine ⟨s, hs, levGL_mem_omega_of_sq (by omega) s hsq, levGL h * c₁, ?_, t,
    levGL_mem_omega_of_sq (by omega) t htq,
    ((h⁻¹ : GL (Fin n) K).1)ᵀ * B * (h⁻¹ : GL (Fin n) K).1, h.1 * C * h.1ᵀ, ?_, ?_, ?_⟩
  · exact (isoGrp (StatedQuadPlus n K)).mul_mem (isoGrp_levGL h) hc₁
  · exact hB.conj ((h⁻¹ : GL (Fin n) K).1)
  · have := hC.conj (h.1ᵀ)
    rwa [Matrix.transpose_transpose] at this
  · have e2 := lev_conj_cell h P B C
    rw [hPe] at e2
    calc (levGL h * c₁) * g * (levGL h * c₁)⁻¹
        = levGL h * (c₁ * g * c₁⁻¹) * (levGL h)⁻¹ := by group
      _ = _ := by rw [e, e2]

/-- `PΩ⁺_{2n}(K)`, `n ≥ 4`, assuming the spinor-norm property `SQCell` (inputs: `siegel_R3a_gen`). -/
theorem ore_POmegaPlus_of_SQ (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (hSQ : SQCell n K) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ :=
  ore_POmegaPlus_of_decomp n K (siegelDecomp_gen n hn K hSQ)

/-- `PΩ⁺_{2n}(K)`, `K` finite of characteristic 2, `n ≥ 4`. -/
theorem ore_POmegaPlus_even (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] [CharP K 2] :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ :=
  ore_POmegaPlus_of_SQ n hn K (sqCell_of_char_two n K)

end CFSG.LeanEval.Ore
