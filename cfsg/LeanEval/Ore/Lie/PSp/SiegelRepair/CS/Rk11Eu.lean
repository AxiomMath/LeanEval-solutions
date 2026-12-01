module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases2
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# `rank C = rank B = 1`: the two normal forms and their composite moves

Normal form II (`B = b E_ii`, `C = c E_jj`, `i ≠ j`): moves `C₀ = E_ik + E_ki`,
`B₀ = -b E_jj + E_jk + E_kj` give `A' = (1 - b E_jk)(1 + c E_kj)(1 - b E_ik)`.
Normal form I (`B = b E_ii`, `C = c E_ii`): moves `C₀ = E_ik + E_ki`, `B₀ = E_il + E_li` give
`A' = (1 + c E_li)(1 - b E_ik)`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `A' = 1 - b E_ik - b E_jk + c E_kj - b c E_jj` (form II). -/
@[expose] def PII (i j k : Fin n) (b c : K) : Matrix (Fin n) (Fin n) K :=
  1 - b • Eu i k - b • Eu j k + c • Eu k j - (b * c) • Eu j j

/-- `A' = 1 - b E_ik - b c E_lk + c E_li` (form I). -/
@[expose] def PI (i k l : Fin n) (b c : K) : Matrix (Fin n) (Fin n) K :=
  1 - b • Eu i k - (b * c) • Eu l k + c • Eu l i

lemma moveII {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b c : K) :
    (1 : Matrix (Fin n) (Fin n) K) * (1 - (b • Eu i i) * (Eu i k + Eu k i)) +
      ((-b) • Eu j j + Eu j k + Eu k j) *
        ((c • Eu j j + (Eu i k + Eu k i)) * 1 * (1 - (b • Eu i i) * (Eu i k + Eu k i)) -
          (1 : Matrix (Fin n) (Fin n) K) * (Eu i k + Eu k i)) = PII i j k b c := by
  simp only [PII, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Eu_mul_Eu_same, Eu_mul_Eu_ne, hij, hij.symm, hik, hik.symm, hjk, hjk.symm, ne_eq,
    not_false_eq_true, smul_zero, add_zero, zero_add, sub_zero, smul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma moveI {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (b c : K) :
    (1 : Matrix (Fin n) (Fin n) K) * (1 - (b • Eu i i) * (Eu i k + Eu k i)) +
      (Eu i l + Eu l i) *
        ((c • Eu i i + (Eu i k + Eu k i)) * 1 * (1 - (b • Eu i i) * (Eu i k + Eu k i)) -
          (1 : Matrix (Fin n) (Fin n) K) * (Eu i k + Eu k i)) = PI i k l b c := by
  simp only [PI, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Eu_mul_Eu_same, Eu_mul_Eu_ne, hik, hik.symm, hil, hil.symm, hkl, hkl.symm, ne_eq,
    not_false_eq_true, smul_zero, add_zero, zero_add, sub_zero, smul_smul, neg_smul,
    Matrix.neg_mul, Matrix.mul_neg]
  module

lemma PII_fact {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b c : K) :
    PII i j k b c = (1 + (-b) • Eu j k) * (1 + c • Eu k j) * (1 + (-b) • Eu i k) := by
  simp only [PII, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Eu_mul_Eu_same, Eu_mul_Eu_ne, hij, hij.symm, hik, hik.symm, hjk, hjk.symm,
    ne_eq, not_false_eq_true, smul_zero, add_zero, zero_add, smul_smul, neg_smul, Matrix.neg_mul,
    Matrix.mul_neg]
  module

lemma PI_fact {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (b c : K) :
    PI i k l b c = (1 + c • Eu l i) * (1 + (-b) • Eu i k) := by
  simp only [PI, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Eu_mul_Eu_same, Eu_mul_Eu_ne, hik, hik.symm, hil, hil.symm, hkl, hkl.symm,
    ne_eq, not_false_eq_true, smul_zero, add_zero, zero_add, smul_smul, neg_smul, Matrix.neg_mul,
    Matrix.mul_neg]
  module

lemma det_one_add_Eu {x y : Fin n} (hxy : x ≠ y) (a : K) :
    ((1 : Matrix (Fin n) (Fin n) K) + a • Eu x y).det = 1 := by
  have hi : (1 : Matrix (Fin n) (Fin n) K)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one _)
  have h := det_add_Eu (X := (1 : Matrix (Fin n) (Fin n) K)) (by simp) x y a (by
    rw [hi, Matrix.one_apply_ne hxy.symm])
  rw [h, Matrix.det_one]

lemma det_PII {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b c : K) :
    (PII i j k b c).det = 1 := by
  rw [PII_fact hij hik hjk, Matrix.det_mul, Matrix.det_mul, det_one_add_Eu hjk,
    det_one_add_Eu hjk.symm, det_one_add_Eu hik]
  simp

lemma det_PI {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (b c : K) :
    (PI i k l b c).det = 1 := by
  rw [PI_fact hik hil hkl, Matrix.det_mul, det_one_add_Eu hil.symm, det_one_add_Eu hik]
  simp

lemma not_rank1_of_minor {M : Matrix (Fin n) (Fin n) K} (a1 a2 b1 b2 : Fin n)
    (h : M a1 b1 * M a2 b2 ≠ M a1 b2 * M a2 b1) : ¬ ∃ u v : Fin n → K, vecMulVec u v = M := by
  rintro ⟨u, v, hM⟩
  apply h
  have e : ∀ x y, M x y = u x * v y := fun x y => by rw [← hM]; rfl
  rw [e, e, e, e]; ring

lemma servable_II [Finite K] {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) : SiegelServable n K (PII i j k b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    have := congrFun₂ h i k
    simp [PII, Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm] at this
    exact hb this
  · rintro - 
    refine not_rank1_of_minor i k j k ?_
    simp [PII, Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    exact ⟨hb, hc⟩
  · intro h3
    have h3z := three_eq_zero_psp (K := K) h3
    refine not_rank1_of_minor i j i k ?_
    simp [PII, Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
    exact ⟨fun h => one_ne_zero (by linear_combination h3z - h), hb⟩

lemma servable_I [Finite K] {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) : SiegelServable n K (PI i k l b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    have := congrFun₂ h i k
    simp [PI, Eu_apply, Matrix.one_apply, hik, hil, hkl, hik.symm, hil.symm, hkl.symm] at this
    exact hb this
  · rintro -
    refine not_rank1_of_minor i l i k ?_
    simp [PI, Eu_apply, Matrix.one_apply, hik, hil, hkl, hik.symm, hil.symm, hkl.symm]
    exact ⟨hb, hc⟩
  · intro h3
    have h3z := three_eq_zero_psp (K := K) h3
    refine not_rank1_of_minor i k i k ?_
    simp [PI, Eu_apply, Matrix.one_apply, hik, hil, hkl, hik.symm, hil.symm, hkl.symm]
    exact fun h => one_ne_zero (by linear_combination h3z - h)

lemma Eu_symm (i j : Fin n) (hij : i = j) : (Eu i j : Matrix (Fin n) (Fin n) K)ᵀ = Eu i j := by
  subst hij; rw [Eu_transpose]

lemma cell_II [Finite K] {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spLow (c • Eu j j) * spLev 1 * spUp (b • Eu i i)) : SiegelCell n K g := by
  have hB0 : (((-b) • Eu j j + Eu j k + Eu k j : Matrix (Fin n) (Fin n) K))ᵀ =
      (-b) • Eu j j + Eu j k + Eu k j := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Eu_transpose]; abel
  have hC0 : ((Eu i k + Eu k i : Matrix (Fin n) (Fin n) K))ᵀ = Eu i k + Eu k i := by
    simp only [Matrix.transpose_add, Eu_transpose]; abel
  let A' : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (PII i j k b c)
    (by rw [det_PII hij hik hjk]; exact one_ne_zero)
  refine siegelCell_of_lowup g hg k0 (c • Eu j j) (b • Eu i i) 1 hform _ _ hB0 hC0 1 (Or.inl rfl)
    A' (det_PII hij hik hjk b c) (servable_II hij hik hjk hb hc) ?_
  simp only [Units.val_one, inv_one, Matrix.transpose_one, one_smul]
  exact moveII hij hik hjk b c

lemma cell_I [Finite K] {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spLow (c • Eu i i) * spLev 1 * spUp (b • Eu i i)) : SiegelCell n K g := by
  have hB0 : ((Eu i l + Eu l i : Matrix (Fin n) (Fin n) K))ᵀ = Eu i l + Eu l i := by
    simp only [Matrix.transpose_add, Eu_transpose]; abel
  have hC0 : ((Eu i k + Eu k i : Matrix (Fin n) (Fin n) K))ᵀ = Eu i k + Eu k i := by
    simp only [Matrix.transpose_add, Eu_transpose]; abel
  let A' : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (PI i k l b c)
    (by rw [det_PI hik hil hkl]; exact one_ne_zero)
  refine siegelCell_of_lowup g hg k0 (c • Eu i i) (b • Eu i i) 1 hform _ _ hB0 hC0 1 (Or.inl rfl)
    A' (det_PI hik hil hkl b c) (servable_I hik hil hkl hb hc) ?_
  simp only [Units.val_one, inv_one, Matrix.transpose_one, one_smul]
  exact moveI hik hil hkl b c

end CFSG.LeanEval.Ore
