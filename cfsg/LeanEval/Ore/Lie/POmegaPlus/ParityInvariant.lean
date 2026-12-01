module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelParity

/-!
# The parity invariant `ρ(g) = rank C (mod 2)` of an isometry, and its invariance
under left multiplication by `up`, `low`, `Lev`, and under inversion.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- The parity invariant: the rank of the lower-left block, mod 2. -/
@[expose] noncomputable def rho (g : GL (Fin n ⊕ Fin n) K) : ZMod 2 :=
  ((toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank : ZMod 2)

theorem toBlocks_mul_left (a b c d : Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    toBlocks₁₁ (fromBlocks a b c d * M) = a * toBlocks₁₁ M + b * toBlocks₂₁ M ∧
    toBlocks₂₁ (fromBlocks a b c d * M) = c * toBlocks₁₁ M + d * toBlocks₂₁ M := by
  have hM := fromBlocks_toBlocks M
  constructor
  · conv_lhs => rw [← hM]
    simp [fromBlocks_multiply]
  · conv_lhs => rw [← hM]
    simp [fromBlocks_multiply]

/-- The three block relations of an isometry. -/
theorem iso_relations (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    Alt ((toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ *
        toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) ∧
    Alt ((toBlocks₁₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ *
        toBlocks₂₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) ∧
    (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ *
        toBlocks₂₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
      (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ *
        toBlocks₁₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  set A := toBlocks₁₁ M
  set B := toBlocks₁₂ M
  set C := toBlocks₂₁ M
  set D := toBlocks₂₂ M
  have hMb : M = fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  have hiso := (mem_isoGrp_iff (StatedQuadPlus n K) g).1 hg
  have hiso' : ∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K
      ((fromBlocks A B C D) *ᵥ v) = StatedQuadPlus n K v := by
    intro v; rw [← hMb]; exact hiso v
  have h := (iso_fromBlocks_iff _ _ _ _).1 hiso'
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have := h y 0
    simp only [Matrix.mulVec_zero, add_zero, dotProduct_zero] at this
    rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct']
    exact this
  · intro y
    have := h 0 y
    simp only [Matrix.mulVec_zero, zero_add, zero_dotProduct] at this
    rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct']
    exact this
  · have : Aᵀ * D + Cᵀ * B - 1 = 0 := by
      apply eq_zero_of_dot
      intro x y
      have h1 := h x y
      have h2 := h x 0
      have h3 := h 0 y
      simp only [Matrix.mulVec_zero, add_zero, zero_add, dotProduct_zero, zero_dotProduct] at h2 h3
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h1
      have e1 : (A *ᵥ x) ⬝ᵥ (D *ᵥ y) = x ⬝ᵥ ((Aᵀ * D) *ᵥ y) := by
        rw [mulVec_dotProduct', Matrix.mulVec_mulVec]
      have e2 : (B *ᵥ y) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * B) *ᵥ y) := by
        rw [dotProduct_comm, mulVec_dotProduct', Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.one_mulVec,
        ← e1, ← e2]
      rw [h2, h3] at h1
      linear_combination h1
    exact sub_eq_zero.mp this

/-- Blocks of the inverse of an isometry. -/
theorem iso_inv_val (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    ((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks (toBlocks₂₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ
        (toBlocks₁₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ
        (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ
        (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ := by
  obtain ⟨h1, h2, h3⟩ := iso_relations g hg
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  set A := toBlocks₁₁ M
  set B := toBlocks₁₂ M
  set C := toBlocks₂₁ M
  set D := toBlocks₂₂ M
  have hMb : M = fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  have h3' : Dᵀ * A + Bᵀ * C = 1 := by
    have := congrArg Matrix.transpose h3
    simpa [Matrix.transpose_add, Matrix.transpose_mul] using this
  have h4 : Dᵀ * B + Bᵀ * D = 0 := by
    have := h2.transpose_eq_neg
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [add_comm, this]; simp
  have h5 : Cᵀ * A + Aᵀ * C = 0 := by
    have := h1.transpose_eq_neg
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [add_comm, this]; simp
  have key : fromBlocks Dᵀ Bᵀ Cᵀ Aᵀ * M = 1 := by
    rw [hMb, fromBlocks_multiply]
    rw [h3', h4, h5, add_comm (Cᵀ * B), h3]
    exact fromBlocks_one
  rw [Matrix.coe_units_inv]
  exact (Matrix.inv_eq_left_inv key)

theorem rho_inv (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    rho g⁻¹ = rho g := by
  unfold rho
  rw [iso_inv_val g hg]
  simp [Matrix.rank_transpose]

theorem rho_up (S : Matrix (Fin n) (Fin n) K) (g : GL (Fin n ⊕ Fin n) K) :
    rho (upGL S * g) = rho g := by
  unfold rho
  rw [Units.val_mul, upGL_val, (toBlocks_mul_left _ _ _ _ _).2]
  simp

theorem rho_lev (P : GL (Fin n) K) (g : GL (Fin n ⊕ Fin n) K) :
    rho (levGL P * g) = rho g := by
  unfold rho
  rw [Units.val_mul, levGL_val, (toBlocks_mul_left _ _ _ _ _).2]
  simp only [Matrix.zero_mul, zero_add]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det]
  exact P.isUnit.map Matrix.detMonoidHom |> fun h => by simpa using h

theorem rho_low (T : Matrix (Fin n) (Fin n) K) (hT : Alt T) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ isoGrp (StatedQuadPlus n K)) : rho (lowGL T * g) = rho g := by
  have hg' : lowGL T * g ∈ isoGrp (StatedQuadPlus n K) :=
    (isoGrp (StatedQuadPlus n K)).mul_mem (isoGrp_lowGL hT) hg
  obtain ⟨h1, h2⟩ := block_facts g hg
  obtain ⟨h1', h2'⟩ := block_facts _ hg'
  have p1 := rank_parity _ _ h1 h2
  have p2 := rank_parity _ _ h1' h2'
  have hA : toBlocks₁₁ ((lowGL T * g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
    rw [Units.val_mul, lowGL_val, (toBlocks_mul_left _ _ _ _ _).1]
    simp
  rw [hA] at p2
  unfold rho
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.even_iff] at p1 p2
  omega

end CFSG.LeanEval.Ore
