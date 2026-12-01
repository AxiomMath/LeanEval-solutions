module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.Large

/-!
# Siegel repair: moves

* `siegel_form_of_sp`: a symplectic matrix with invertible `E`-block is `low(C)·Lev(a)·up(B)`.
* `siegelCell_of_block`: to prove `SiegelCell n K g` it suffices to find `k ∈ Sp`, `ε = ±1` such that the
  `E`-block of `k g k⁻¹` is `ε • A` with `A` of determinant 1 and `SiegelServable`.
* `block_up_move` / `block_low_move`: the `E`-block of `up(B₀)·h·up(-B₀)` is `(1+B₀C)A`, of
  `low(C₀)·h·low(-C₀)` is `A(1-BC₀)`, for `h = low(C)Lev(A)up(B)`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma sp_blocks {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M) :
    M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
    M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = M.toBlocks₂₂ᵀ * M.toBlocks₁₂ ∧
    M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 := by
  have e := Matrix.fromBlocks_toBlocks M
  set a := M.toBlocks₁₁; set b := M.toBlocks₁₂; set c := M.toBlocks₂₁; set d := M.toBlocks₂₂
  rw [← e] at hM
  unfold IsSp Jm at hM
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at hM
  have h := Matrix.fromBlocks_inj.1 hM
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : -(cᵀ * a) + aᵀ * c = 0 := by simpa using h1
    exact (neg_add_eq_zero.1 this).symm
  · have : -(dᵀ * b) + bᵀ * d = 0 := by simpa using h4
    exact (neg_add_eq_zero.1 this).symm
  · rw [sub_eq_add_neg, add_comm]; simpa using h2


lemma siegel_form_of_sp {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M)
    (hu : IsUnit M.toBlocks₁₁.det) :
    ∃ C B : Matrix (Fin n) (Fin n) K, Cᵀ = C ∧ Bᵀ = B ∧
      M = spLow C * fromBlocks M.toBlocks₁₁ 0 0 (M.toBlocks₁₁⁻¹)ᵀ * spUp B := by
  obtain ⟨h1, h2, h3⟩ := sp_blocks hM
  have e := Matrix.fromBlocks_toBlocks M
  set a := M.toBlocks₁₁ with ha
  set b := M.toBlocks₁₂ with hb
  set c := M.toBlocks₂₁ with hc
  set d := M.toBlocks₂₂ with hd
  have i1 : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have i2 : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul _ hu
  have t1 : aᵀ * (a⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
  have t2 : (a⁻¹)ᵀ * aᵀ = 1 := by rw [← Matrix.transpose_mul, i1, Matrix.transpose_one]
  have hcs : cᵀ = aᵀ * c * a⁻¹ := by
    calc cᵀ = cᵀ * (a * a⁻¹) := by rw [i1, mul_one]
      _ = (cᵀ * a) * a⁻¹ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [← h1]
  have hC : (c * a⁻¹)ᵀ = c * a⁻¹ := by
    rw [Matrix.transpose_mul, hcs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t2, one_mul]
  have hdd : d = (a⁻¹)ᵀ + c * a⁻¹ * b := by
    have : aᵀ * d = 1 + cᵀ * b := by rw [← h3]; abel
    calc d = ((a⁻¹)ᵀ * aᵀ) * d := by rw [t2, one_mul]
      _ = (a⁻¹)ᵀ * (aᵀ * d) := by rw [Matrix.mul_assoc]
      _ = (a⁻¹)ᵀ + ((a⁻¹)ᵀ * cᵀ) * b := by rw [this, Matrix.mul_add, mul_one, Matrix.mul_assoc]
      _ = _ := by
        have : (a⁻¹)ᵀ * cᵀ = c * a⁻¹ := by rw [← Matrix.transpose_mul, hC]
        rw [this]
  refine ⟨c * a⁻¹, a⁻¹ * b, hC, ?_, ?_⟩
  · have key : bᵀ * (a⁻¹)ᵀ + bᵀ * (c * a⁻¹ * b) = a⁻¹ * b + bᵀ * (c * a⁻¹ * b) := by
      have h2' := h2
      rw [hdd] at h2'
      have hC2 : ∀ X : Matrix (Fin n) (Fin n) K, (a⁻¹)ᵀ * (cᵀ * X) = c * (a⁻¹ * X) := by
        intro X
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hC, Matrix.mul_assoc]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul, hC,
        Matrix.transpose_transpose, Matrix.mul_assoc, hC2] at h2' ⊢
      exact h2'
    rw [Matrix.transpose_mul]
    exact add_right_cancel key
  · conv_lhs => rw [← e]
    simp only [spLow, spUp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, i1, one_mul]
    · rw [Matrix.mul_assoc, i2, mul_one]
    · rw [Matrix.mul_assoc c a⁻¹ a, i2, mul_one, hdd, add_comm, Matrix.mul_assoc]


lemma spLev_inv_coe (A : GL (Fin n) K) :
    ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (A : Matrix (Fin n) (Fin n) K)⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  exact Units.mul_inv A

lemma siegel_core {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hsp : IsSp M) (ε : K)
    (hεε : ε * ε = 1) (A : GL (Fin n) K) (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1)
    (hblock : M.toBlocks₁₁ = ε • (A : Matrix (Fin n) (Fin n) K)) :
    ∃ C B : Matrix (Fin n) (Fin n) K, Cᵀ = C ∧ Bᵀ = B ∧ M = ε • (spLow C * spLev A * spUp B) := by
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hεε
  have hdetε : (ε • (A : Matrix (Fin n) (Fin n) K)).det = ε ^ n := by
    rw [Matrix.det_smul, hdet, mul_one, Fintype.card_fin]
  have hu : IsUnit M.toBlocks₁₁.det := by
    rw [hblock, hdetε]; exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ hε0))
  obtain ⟨C, B, hC, hB, hM⟩ := siegel_form_of_sp hsp hu
  refine ⟨C, B, hC, hB, ?_⟩
  have hinv : (ε • (A : Matrix (Fin n) (Fin n) K))⁻¹ = ε • (A : Matrix (Fin n) (Fin n) K)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hεε, one_smul]
    exact Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one)
  have hlev : fromBlocks (ε • (A : Matrix (Fin n) (Fin n) K)) 0 0
      ((ε • (A : Matrix (Fin n) (Fin n) K))⁻¹)ᵀ = ε • spLev A := by
    unfold spLev
    rw [hinv, spLev_inv_coe, Matrix.transpose_smul, Matrix.fromBlocks_smul, smul_zero]
  rw [hblock, hlev] at hM
  rw [hM, Matrix.mul_smul, Matrix.smul_mul]

/-- To prove `SiegelCell` it suffices to exhibit `k ∈ Sp`, `ε = ±1` with `E`-block of `k g k⁻¹` equal to
`ε • A`, `det A = 1`, `A` servable. -/
theorem siegelCell_of_block [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k : StatedSp n K) (ε : K) (hε : ε = 1 ∨ ε = -1) (A : GL (Fin n) K)
    (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1)
    (hS : SiegelServable n K (A : Matrix (Fin n) (Fin n) K))
    (hblock : ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).toBlocks₁₁ = ε • (A : Matrix (Fin n) (Fin n) K)) :
    SiegelCell n K g := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have hsp : IsSp ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
    have := isSp_of_mem (k * ⟨g, hg⟩ * k⁻¹)
    simpa using this
  obtain ⟨C, B, hC, hB, hM⟩ := siegel_core hsp ε hεε A hdet hblock
  exact ⟨k, k.2, ε, hε, C, B, A, hC, hB, hdet, hS, hM⟩


lemma block_up_move (C B B₀ : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)).toBlocks₁₁ =
      (1 + B₀ * C) * (A : Matrix (Fin n) (Fin n) K) := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
  simp [Matrix.add_mul, Matrix.mul_assoc]

lemma block_low_move (C B C₀ : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀)).toBlocks₁₁ =
      (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
  simp [Matrix.mul_sub, Matrix.mul_assoc, sub_eq_add_neg]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg]


lemma conj_coe (s k0 : StatedSp n K) (g : GL (Fin n ⊕ Fin n) K) :
    ((((s * k0 : StatedSp n K)) : GL (Fin n ⊕ Fin n) K) * g *
      (((s * k0 : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)⁻¹) =
    (s : GL (Fin n ⊕ Fin n) K) * ((k0 : GL (Fin n ⊕ Fin n) K) * g * (k0 : GL (Fin n ⊕ Fin n) K)⁻¹) *
      (s : GL (Fin n ⊕ Fin n) K)⁻¹ := by
  simp [mul_assoc]

/-- Repair by conjugating with `up(B₀)`: new `E`-block `(1 + B₀C)A`. -/
theorem siegelCell_of_up [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (B₀ : Matrix (Fin n) (Fin n) K) (hB₀ : B₀ᵀ = B₀) (ε : K) (hε : ε = 1 ∨ ε = -1) (A' : GL (Fin n) K)
    (hdet : (A' : Matrix (Fin n) (Fin n) K).det = 1)
    (hS : SiegelServable n K (A' : Matrix (Fin n) (Fin n) K))
    (h : (1 + B₀ * C) * (A : Matrix (Fin n) (Fin n) K) = ε • (A' : Matrix (Fin n) (Fin n) K)) :
    SiegelCell n K g := by
  refine siegelCell_of_block g hg (spGL (uU B₀) (isSp_uU hB₀) * k0) ε hε A' hdet hS ?_
  rw [conj_coe, Units.val_mul, Units.val_mul, hform]
  have : (((spGL (uU B₀) (isSp_uU hB₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
      GL (Fin n ⊕ Fin n) K) = ((spGL (uU (-B₀)) (isSp_uU (by simp [hB₀])) : StatedSp n K) :
      GL (Fin n ⊕ Fin n) K) := by
    have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uU_inv hB₀)
    simpa using this
  rw [this]
  show (spUp B₀ * (spLow C * spLev A * spUp B) * spUp (-B₀)).toBlocks₁₁ = _
  rw [block_up_move, h]

/-- Repair by conjugating with `low(C₀)`: new `E`-block `A(1 - BC₀)`. -/
theorem siegelCell_of_low [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (C₀ : Matrix (Fin n) (Fin n) K) (hC₀ : C₀ᵀ = C₀) (ε : K) (hε : ε = 1 ∨ ε = -1) (A' : GL (Fin n) K)
    (hdet : (A' : Matrix (Fin n) (Fin n) K).det = 1)
    (hS : SiegelServable n K (A' : Matrix (Fin n) (Fin n) K))
    (h : (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) = ε • (A' : Matrix (Fin n) (Fin n) K)) :
    SiegelCell n K g := by
  refine siegelCell_of_block g hg (spGL (uL C₀) (isSp_uL hC₀) * k0) ε hε A' hdet hS ?_
  rw [conj_coe, Units.val_mul, Units.val_mul, hform]
  have : (((spGL (uL C₀) (isSp_uL hC₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
      GL (Fin n ⊕ Fin n) K) = ((spGL (uL (-C₀)) (isSp_uL (by simp [hC₀])) : StatedSp n K) :
      GL (Fin n ⊕ Fin n) K) := by
    have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uL_inv hC₀)
    simpa using this
  rw [this]
  show (spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀)).toBlocks₁₁ = _
  rw [block_low_move, h]


/-- composite move: `E`-block of `up(B₀)·low(C₀)·h·low(-C₀)·up(-B₀)` for `h = low(C)Lev(A)up(B)` is
`A(1-BC₀) + B₀((C+C₀)A(1-BC₀) - A⁻ᵀC₀)`. -/
lemma block_lowup_move (C B B₀ C₀ : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spUp B₀ * (spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀)) * spUp (-B₀)).toBlocks₁₁ =
      (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) +
        B₀ * ((C + C₀) * (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) -
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * C₀) := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, sub_eq_add_neg]
  abel

/-- Repair by the composite move `up(B₀)·low(C₀)`. -/
theorem siegelCell_of_lowup [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (B₀ C₀ : Matrix (Fin n) (Fin n) K) (hB₀ : B₀ᵀ = B₀) (hC₀ : C₀ᵀ = C₀) (ε : K)
    (hε : ε = 1 ∨ ε = -1) (A' : GL (Fin n) K)
    (hdet : (A' : Matrix (Fin n) (Fin n) K).det = 1)
    (hS : SiegelServable n K (A' : Matrix (Fin n) (Fin n) K))
    (h : (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) +
        B₀ * ((C + C₀) * (A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀) -
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * C₀) = ε • (A' : Matrix (Fin n) (Fin n) K)) :
    SiegelCell n K g := by
  refine siegelCell_of_block g hg (spGL (uU B₀) (isSp_uU hB₀) * (spGL (uL C₀) (isSp_uL hC₀) * k0)) ε hε
    A' hdet hS ?_
  rw [conj_coe, conj_coe, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, hform]
  have h1 : (((spGL (uU B₀) (isSp_uU hB₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
      GL (Fin n ⊕ Fin n) K) = ((spGL (uU (-B₀)) (isSp_uU (by simp [hB₀])) : StatedSp n K) :
      GL (Fin n ⊕ Fin n) K) := by
    have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uU_inv hB₀)
    simpa using this
  have h2 : (((spGL (uL C₀) (isSp_uL hC₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
      GL (Fin n ⊕ Fin n) K) = ((spGL (uL (-C₀)) (isSp_uL (by simp [hC₀])) : StatedSp n K) :
      GL (Fin n ⊕ Fin n) K) := by
    have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uL_inv hC₀)
    simpa using this
  rw [h1, h2]
  show (spUp B₀ * (spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀)) * spUp (-B₀)).toBlocks₁₁ = _
  rw [block_lowup_move, h]

end CFSG.LeanEval.Ore
