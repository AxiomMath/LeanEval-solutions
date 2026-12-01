module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.Transv
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Refl
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZAll
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZCent
public import LeanEval.Ore.Lie.PSL.SmallField.Criterion

/-!
# Thompson's theorem over `F₃` (skeleton): reduction to the "good" elements

`thompson_SL_three` : every non-central `g ∈ SL_n(F₃)`, `n ≥ 3`, is `[x,y]·z`, `z` central.
* `rank (g - 1) = 1` (transvection): `transvection_comm_any` (proved, all fields);
* `n` even and `rank (g + 1) = 1` (`g = -(transvection)`): `-1 ∈ SL_n` is central and `-g` is a transvection;
* the remaining *good* elements: `thompson_good_three` (SORRIED), see `F3_PLAN.md`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- (SORRIED) over `F₃`, `n` odd: `g` with `rank (g + 1) = 1` (a reflection, `g ~ diag(1,-1,…,-1)`) is a
commutator: `-1_{2} = [i, j]` in `Q₈ ⊂ SL₂(F₃)` on each plane of a decomposition of `ker (g+1)`. -/
theorem reflection_comm_three (n : ℕ) (hodd : Odd n) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 3) (g : Matrix.SpecialLinearGroup (Fin n) K)
    (h : ((g : Matrix (Fin n) (Fin n) K) + 1).rank = 1) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin n) K, g = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨u, w, hu, -, hg⟩ := exists_vecMulVec_of_rank_eq_one h
  exact F3Refl.core m hK g.1 g.2 u w hu hg

/-- the good case over `F₃`, from `T_all3` (architecture Z) -/
theorem thompson_good_three (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 3) (g : Matrix.SpecialLinearGroup (Fin n) K)
    (hg : g ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K))
    (h1 : ((g : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1)
    (h2 : Even n → ((g : Matrix (Fin n) (Fin n) K) + 1).rank ≠ 1) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin n) K, g = x * y * x⁻¹ * y⁻¹ := by
  by_cases h3 : ((g : Matrix (Fin n) (Fin n) K) + 1).rank = 1
  · exact reflection_comm_three n (Nat.not_even_iff_odd.1 fun he => h2 he h3) K hK g h3
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have hgood : F3.GoodZ (g : Matrix (Fin (j+3)) (Fin (j+3)) K) := by
    have hscal : ∀ c : K, (g : Matrix (Fin (j+3)) (Fin (j+3)) K) = c • 1 → False := by
      intro c h
      apply hg
      rw [Subgroup.mem_center_iff]
      intro z
      apply Subtype.ext
      show (z : Matrix (Fin (j+3)) (Fin (j+3)) K) * (g : Matrix (Fin (j+3)) (Fin (j+3)) K) =
        (g : Matrix (Fin (j+3)) (Fin (j+3)) K) * (z : Matrix (Fin (j+3)) (Fin (j+3)) K)
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    refine ⟨g.2, h1, h3, fun _ h => hscal 1 (by rw [h, one_smul]), fun _ h => hscal (-1) (by rw [h]; simp)⟩
  have e0 : (Pi.single 0 1 : Fin (j+3) → K) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  obtain ⟨B, E, hB, hE, hgBE, -, -⟩ := F3.T_all3 hK j _ hgood _ _ e0 e0
  set M : Matrix (Fin (j+3)) (Fin (j+3)) K := E⁻¹ with hMdef
  have hMdet : M.det = 1 := F3.clsZ_det (by omega) hE
  have hMu : IsUnit M.det := by rw [hMdet]; exact isUnit_one
  have hEM : E = M⁻¹ := (Matrix.nonsing_inv_nonsing_inv E (by
    have : IsUnit E.det := by
      by_contra hne
      have : E⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit E hne
      rw [hMdef, this] at hMdet; simp at hMdet
    exact this)).symm
  let Dsl : Matrix.SpecialLinearGroup (Fin (j+3)) K := ⟨M, hMdet⟩
  have hgD : ((g * Dsl : Matrix.SpecialLinearGroup (Fin (j+3)) K) : Matrix (Fin (j+3)) (Fin (j+3)) K) = B := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hgBE]
    show B * E * M = B
    rw [Matrix.mul_assoc, hEM, Matrix.nonsing_inv_mul _ hMu, Matrix.mul_one]
  obtain ⟨P, hP⟩ := F3.clsZ_conj hE hB
  have hP' : (P : Matrix (Fin (j+3)) (Fin (j+3)) K) * (Dsl : Matrix (Fin (j+3)) (Fin (j+3)) K) =
      ((g * Dsl : Matrix.SpecialLinearGroup (Fin (j+3)) K) : Matrix (Fin (j+3)) (Fin (j+3)) K) * P := by
    rw [hgD]
    show (P : Matrix (Fin (j+3)) (Fin (j+3)) K) * M = B * P
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hK' : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card]; exact hK
  haveI : Finite K := inferInstance
  obtain ⟨S, hS⟩ := exists_sl_conj_of_gl_conj g Dsl P hP' (fun c =>
    F3.clsZ_centralizer_det hK' (by omega) hE c)
  exact ⟨S, Dsl, hS⟩

theorem thompson_SL_three (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 3) (g : Matrix.SpecialLinearGroup (Fin n) K)
    (hg : g ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    ∃ x y z : Matrix.SpecialLinearGroup (Fin n) K,
      z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ∧ g = (x * y * x⁻¹ * y⁻¹) * z := by
  by_cases h1 : ((g : Matrix (Fin n) (Fin n) K) - 1).rank = 1
  · obtain ⟨x, y, h⟩ := transvection_comm_any hn g h1
    exact ⟨x, y, 1, Subgroup.one_mem _, by rw [h]; simp⟩
  by_cases h2 : Even n ∧ ((g : Matrix (Fin n) (Fin n) K) + 1).rank = 1
  · obtain ⟨he, hr⟩ := h2
    have hdet : (-1 : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; simpa using he.neg_one_pow
    let m1 : Matrix.SpecialLinearGroup (Fin n) K := ⟨-1, hdet⟩
    have hm1 : m1 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) := by
      rw [Subgroup.mem_center_iff]
      intro h
      apply Subtype.ext
      show (h : Matrix (Fin n) (Fin n) K) * (-1) = (-1) * (h : Matrix (Fin n) (Fin n) K)
      simp
    have hr' : (((m1 * g : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1).rank = 1 := by
      have : ((m1 * g : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1
          = -((g : Matrix (Fin n) (Fin n) K) + 1) := by
        show (-1 : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) - 1 = _
        rw [neg_one_mul]; abel
      rw [this]
      have hneg : ∀ M : Matrix (Fin n) (Fin n) K, (-M).rank = M.rank := by
        intro M; unfold Matrix.rank
        have : (-M).mulVecLin = -M.mulVecLin := LinearMap.ext fun v => by simp [Matrix.neg_mulVec]
        rw [this, LinearMap.range_neg]
      rw [hneg]; exact hr
    obtain ⟨x, y, h⟩ := transvection_comm_any hn (m1 * g) hr'
    have hc := Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ hm1) g
    refine ⟨x, y, m1⁻¹, (Subgroup.inv_mem _ hm1), ?_⟩
    rw [← h, mul_assoc, hc, ← mul_assoc, mul_inv_cancel, one_mul]
  · push Not at h2
    obtain ⟨x, y, h⟩ := thompson_good_three n hn K hK g hg h1 (fun he => h2 he)
    exact ⟨x, y, 1, Subgroup.one_mem _, by rw [h]; simp⟩

end CFSG.LeanEval.Ore
