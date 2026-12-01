module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases
public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

public section


namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]


/-- the algebra of the move: for symmetric rank-one `C = u vᵀ` there is a symmetric `B₀` with
`1 + B₀ C = 1 + w vᵀ`, `vᵀw = 0`, and `w vᵀ` has a nonzero off-diagonal entry. -/
lemma trv_alg (hn : 3 ≤ n) {C : Matrix (Fin n) (Fin n) K} (hCs : Cᵀ = C) (hC : C ≠ 0)
    {u v : Fin n → K} (huv : vecMulVec u v = C) :
    ∃ (B₀ : Matrix (Fin n) (Fin n) K) (w : Fin n → K), B₀ᵀ = B₀ ∧ v ⬝ᵥ w = 0 ∧
      1 + B₀ * C = 1 + vecMulVec w v ∧ ∃ a b, a ≠ b ∧ vecMulVec w v a b ≠ 0 := by
  have hu : u ≠ 0 := by rintro rfl; apply hC; rw [← huv]; simp
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨j, hij, -⟩ := exists_other (i := i) (j := i) hn
  have hji : j ≠ i := hij.symm
  have hsym : ∀ a b, u a * v b = u b * v a := by
    intro a b
    have := congrFun₂ hCs b a
    rw [← huv] at this
    simpa [vecMulVec_apply] using this
  have hv : v = (v i / u i) • u := by
    ext b
    have := hsym i b
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination this
  set d := v i / u i with hd
  set w : Fin n → K := u i • Pi.single j 1 - u j • Pi.single i 1 with hw
  set z : Fin n → K := (u i)⁻¹ • Pi.single i 1 with hz
  have huw : u ⬝ᵥ w = 0 := by
    simp [hw, dotProduct_sub, dotProduct_smul, dotProduct_single]
    ring
  have hvw : v ⬝ᵥ w = 0 := by rw [hv, smul_dotProduct, huw, smul_zero]
  have hzu : z ⬝ᵥ u = 1 := by
    simp [hz, smul_dotProduct, single_dotProduct]
    exact inv_mul_cancel₀ hi
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  refine ⟨vecMulVec w z + vecMulVec z w, w, ?_, hvw, ?_, j, i, hji, ?_⟩
  · ext a b; simp [vecMulVec_apply]; ring
  · have e : (vecMulVec w z + vecMulVec z w) *ᵥ u = w := by
      rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hzu, hwu]
      simp
    rw [← huv, Matrix.mul_vecMulVec, e]
  · have hvi : v i ≠ 0 := by
      intro h0
      apply hC
      have : v = 0 := by rw [hv, show d = 0 by simp [hd, h0], zero_smul]
      rw [← huv, this]; simp
    simp [vecMulVec_apply, hw, Pi.single_apply, hji]
    exact ⟨hi, hvi⟩

/-- `A = 1`, `rank C = 1`, `B = 0`: `g` is a transvection `low(λvvᵀ)`; only `q ≥ 3` (by `h2`), `(q,n) ≠ (3,3)` (by `h3`); needs `ε = -1` (or a composite move for `q ≥ 4`). -/
theorem repair_CS_trv (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (hA : (A : Matrix (Fin n) (Fin n) K) = 1) (hr : ∃ u v : Fin n → K, vecMulVec u v = C)
    (hB : B = 0) : SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdetA, k, hk⟩ := hD
  obtain ⟨u, v, huv⟩ := hr
  obtain ⟨B₀, w, hB₀, hvw, hmove, a, b, hab, hne⟩ := trv_alg hn hCs hC huv
  have hA1 : A = 1 := Units.ext hA
  have hrk : ∃ x y : Fin n ⊕ Fin n → K,
      vecMulVec x y = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 := by
    set kG : GL (Fin n ⊕ Fin n) K := (k : GL (Fin n ⊕ Fin n) K) with hkG
    have hk' : ((kG * g * kG⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        spLow C := by
      rw [hkG, hk, hA1, hB]; simp [spLev, spUp]
    have hg' : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        ((kG⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * spLow C *
          (kG : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
      rw [← hk']
      simp [Units.val_mul, Matrix.mul_assoc]
    have hlow : spLow C - 1 = vecMulVec (Sum.elim 0 u) (Sum.elim v 0) := by
      ext (i | i) (j | j) <;> simp [spLow, vecMulVec_apply, Matrix.one_apply, ← huv]
    refine ⟨((kG⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ
      Sum.elim 0 u, Sum.elim v 0 ᵥ* (kG : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K), ?_⟩
    have : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 =
        ((kG⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * (spLow C - 1) *
          (kG : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hg']
      simp
    rw [this, hlow, Matrix.mul_vecMulVec, vecMulVec_mul]
  have hdet : (1 + vecMulVec w v).det = 1 := by
    rw [det_one_add_vecMulVec', hvw]; simp
  let A' : GL (Fin n) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + vecMulVec w v) (by rw [hdet]; exact one_ne_zero)
  have hA' : (A' : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec w v := rfl
  have hS : SiegelServable n K (A' : Matrix (Fin n) (Fin n) K) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c h
      have := congrFun₂ h a b
      rw [hA'] at this
      apply hne
      simpa [Matrix.one_apply, hab] using this
    · rintro (⟨h, -⟩ | ⟨h, h'⟩)
      · exact fun _ => h2 h hrk
      · exact fun _ => (h3 h h').1 hrk
    · intro hq
      rintro ⟨x, y, e⟩
      have hn4 : 4 ≤ n := by
        by_contra h
        exact (h3 hq (by omega)).1 hrk
      have h2ne : (2 : K) ≠ 0 := by
        apply Ring.two_ne_zero
        haveI := Fintype.ofFinite K
        intro h
        have := FiniteField.even_card_iff_char_two.1 h
        rw [Fintype.card_eq_nat_card, hq] at this
        exact absurd this (by decide)
      have hone : (1 : Matrix (Fin n) (Fin n) K) =
          vecMulVec ((2 : K)⁻¹ • x) y + vecMulVec (-((2 : K)⁻¹ • w)) v := by
        rw [hA'] at e
        ext i j
        have := congrFun₂ e i j
        simp only [Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          at this ⊢
        have h2i : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
        split_ifs at this ⊢ <;>
          first | linear_combination (-(2 : K)⁻¹) * this - h2i | linear_combination (-(2 : K)⁻¹) * this
      have hsub : (⊤ : Submodule K (Fin n → K)) ≤
          Submodule.span K (Set.range ![(2 : K)⁻¹ • x, -((2 : K)⁻¹ • w)]) := by
        intro t _
        have ht : t = (y ⬝ᵥ t) • ((2 : K)⁻¹ • x) + (v ⬝ᵥ t) • (-((2 : K)⁻¹ • w)) := by
          have := congrArg (· *ᵥ t) hone
          simpa only [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec, op_smul_eq_smul] using this
        rw [ht]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have h1 := Submodule.finrank_mono hsub
      have h2' := finrank_range_le_card (R := K) ![(2 : K)⁻¹ • x, -((2 : K)⁻¹ • w)]
      simp only [Set.finrank, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at h1 h2'
      omega
  refine siegelCell_of_up g hg k C B A (by rw [hk, hA1, hB]) B₀ hB₀ 1 (Or.inl rfl) A' hdet hS ?_
  rw [hA, one_smul, mul_one, hA']
  exact hmove

end CFSG.LeanEval.Ore
