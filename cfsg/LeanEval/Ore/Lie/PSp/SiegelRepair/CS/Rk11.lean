module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Rk11Eu
public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma sym_rank1 {C : Matrix (Fin n) (Fin n) K} (hCt : Cᵀ = C)
    (hr : ∃ u v : Fin n → K, vecMulVec u v = C) (hC : C ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ x : Fin n → K, x ≠ 0 ∧ C = c • vecMulVec x x := by
  obtain ⟨u, v, rfl⟩ := hr
  have hu : u ≠ 0 := by rintro rfl; apply hC; simp
  obtain ⟨i, hi0⟩ := Function.ne_iff.1 hu
  have hi : u i ≠ 0 := hi0
  have hsym : ∀ b, v b * u i = u b * v i := fun b => by
    have := congrFun₂ hCt i b
    simp only [Matrix.transpose_apply, vecMulVec_apply] at this
    linear_combination (-1 : K) * this
  have hvb : ∀ b, v b = (v i / u i) * u b := fun b => by
    field_simp
    linear_combination hsym b
  refine ⟨v i / u i, ?_, u, hu, ?_⟩
  · intro h0; apply hC; ext a b; simp [vecMulVec_apply, hvb b, h0]
  · ext a b; simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hvb b]; ring

lemma lev_conj [Finite K] (R : Matrix (Fin n) (Fin n) K) (hR : IsUnit R.det) (C B : Matrix (Fin n) (Fin n) K)
    (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev 1 * spUp B) :
    ∃ k1 : StatedSp n K, ((((k1 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k1 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spLow (Rᵀ * C * R) * spLev 1 * spUp (R⁻¹ * B * (R⁻¹)ᵀ) := by
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  have hRi : IsUnit R⁻¹.det := Matrix.isUnit_det_of_right_inverse i1
  have hii : R⁻¹⁻¹ = R := Matrix.nonsing_inv_nonsing_inv _ hR
  have t1 : Rᵀ * (R⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, i1, Matrix.transpose_one]
  have t2 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
  have sq := isSp_levM hRi
  have sq' := isSp_levM hR
  have lq : levM R⁻¹ * levM R = 1 := by rw [levM_mul, i1, levM_one]
  set c := spGL _ sq
  have hc : c⁻¹ = spGL _ sq' := spGL_inv sq sq' lq
  refine ⟨c * k0, ?_⟩
  have key : (((c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
      ((c : GL (Fin n ⊕ Fin n) K) * (((k0 : GL (Fin n ⊕ Fin n) K)) * g *
        ((k0 : GL (Fin n ⊕ Fin n) K))⁻¹) * (((c⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)) := by
    simp [mul_assoc]
  rw [key]
  simp only [Units.val_mul, hk, hc, spGL_coe, Subgroup.coe_mul]
  have ec : (((c : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = levM R⁻¹ := rfl
  rw [ec]
  have e1 : (spLev (1 : GL (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 := by
    rw [coe_spLev_eq]; simp [levM_one]
  rw [e1]
  simp only [levM, hii, spLow, spUp, Matrix.mul_one, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simpa using i1
  · simp [Matrix.mul_assoc]
  · simp [Matrix.mul_assoc]
  · simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, t2]
    rw [← Matrix.mul_assoc R R⁻¹, i2, Matrix.one_mul, t1]

lemma conjC_eq {R : Matrix (Fin n) (Fin n) K} (c : K) (x z : Fin n → K) (hxR : x ᵥ* R = z) :
    Rᵀ * (c • vecMulVec x x) * R = c • vecMulVec z z := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_transpose, hxR]

lemma conjB_eq {R : Matrix (Fin n) (Fin n) K} (hR : IsUnit R.det) (b : K) (y w : Fin n → K)
    (hRe : R *ᵥ w = y) :
    R⁻¹ * (b • vecMulVec y y) * (R⁻¹)ᵀ = b • vecMulVec w w := by
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have hw : R⁻¹ *ᵥ y = w := by rw [← hRe, Matrix.mulVec_mulVec, i1, Matrix.one_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, hw]

/-- `A = 1`, `rank C = 1`, `rank B ≤ 1` (so `g \u2243 low(λ v vᵀ) up(μ w wᵀ)`) with `B ≠ 0`: needs a composite move `siegelCell_of_lowup`. -/
theorem repair_CS_rk11 (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (hA : (A : Matrix (Fin n) (Fin n) K) = 1) (hr : ∃ u v : Fin n → K, vecMulVec u v = C)
    (hr2 : ∃ u v : Fin n → K, vecMulVec u v = B) (hB : B ≠ 0) : SiegelCell n K g := by
  obtain ⟨hCt, hBt, hdet, k0, hk⟩ := hD
  have hA1 : A = 1 := Units.ext (by rw [hA]; rfl)
  subst hA1
  obtain ⟨c, hc0, x, hx, hCx⟩ := sym_rank1 hCt hr hC
  obtain ⟨b, hb0, y, hy, hBy⟩ := sym_rank1 hBt hr2 hB
  rw [hCx, hBy] at hk
  by_cases hν : x ⬝ᵥ y = 0
  · obtain ⟨i, j, hij, R, hR, hRe, hxR⟩ := nf_zero y x hy hx hν
    obtain ⟨k, hik, hjk⟩ := exists_other (i := i) (j := j) hn
    obtain ⟨k1, hk1⟩ := lev_conj R hR _ _ g k0 hk
    rw [conjC_eq c x _ hxR, conjB_eq hR b y _ hRe, ← Eu_eq_vecMulVec, ← Eu_eq_vecMulVec] at hk1
    exact cell_II hij hik hjk hb0 hc0 g hg k1 hk1
  · obtain ⟨i, R, hR, hRe, hxR⟩ := nf_ne y x hy hx hν
    obtain ⟨k, l, hik, hil, hkl⟩ := exists_two_other i hn
    obtain ⟨k1, hk1⟩ := lev_conj R hR _ _ g k0 hk
    rw [conjC_eq c x _ hxR, conjB_eq hR b y _ hRe, ← Eu_eq_vecMulVec] at hk1
    have e : (c • vecMulVec ((x ⬝ᵥ y) • (Pi.single i 1 : Fin n → K))
        ((x ⬝ᵥ y) • (Pi.single i 1 : Fin n → K))) = (c * ((x ⬝ᵥ y) * (x ⬝ᵥ y))) • Eu i i := by
      rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, Eu_eq_vecMulVec, smul_smul, smul_smul]
      congr 1; ring
    rw [e] at hk1
    exact cell_I hik hil hkl hb0 (mul_ne_zero hc0 (mul_ne_zero hν hν)) g hg k1 hk1


end CFSG.LeanEval.Ore
