module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo5
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo4
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo3
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitLarge

/-!
Choice of `u` for `split_exists3_four_lo` (`n = 4`, `rank (A - 1) = 2`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem finrank_comap_le_aux {n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin n → K)) (W : Submodule K (Fin n → K)) :
    finrank K (W.comap f) ≤ finrank K W + finrank K (LinearMap.ker f) := by
  have h := finrank_le_map_add_inf_ker f (W.comap f)
  have h1 : finrank K ((W.comap f).map f) ≤ finrank K W :=
    Submodule.finrank_mono (Submodule.map_comap_le f W)
  have h2 : finrank K (W.comap f ⊓ LinearMap.ker f : Submodule K (Fin n → K)) ≤
      finrank K (LinearMap.ker f) := Submodule.finrank_mono inf_le_right
  omega

theorem mulVec_z (hK : Fintype.card K = 3) (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (z : Fin (2 + 2) → K) (hz : (A + 1) *ᵥ z = 0) : (A - 1) *ᵥ z = z := by
  have h3 := three_eq_zero hK
  funext i
  have := congrFun hz i
  simp only [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at this
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination this - z i * h3

/-- the determinant obstruction: `A + 1` and `A - 1` cannot both have a kernel meeting `A - 1`'s image -/
theorem no_eigen_pair (hK : Fintype.card K = 3) (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (hdet : A.det = 1) (hI2 : (A - 1).rank = 2) (z e : Fin (2 + 2) → K)
    (hz0 : z ≠ 0) (hz : (A + 1) *ᵥ z = 0) (he0 : e ≠ 0) (he : (A - 1) *ᵥ e = 0)
    (heI : e ∈ LinearMap.range (A - 1).mulVecLin) : False := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero3 hK
  have hzM := mulVec_z hK A z hz
  have hzI : z ∈ LinearMap.range (A - 1).mulVecLin := ⟨z, by rw [Matrix.mulVecLin_apply, hzM]⟩
  have hAz : A *ᵥ z = -z := by
    have : A *ᵥ z + z = 0 := by simpa [add_mulVec] using hz
    exact eq_neg_of_add_eq_zero_left this
  have hAe : A *ᵥ e = e := by
    have : A *ᵥ e - e = 0 := by simpa [sub_mulVec] using he
    exact sub_eq_zero.1 this
  have hd := det_eq_neg_one_of (F := K) (V := Fin (2 + 2) → K) h2 (Matrix.toLin' A)
    (LinearMap.range (A - 1).mulVecLin) (fun x => ⟨x, by
      simp [Matrix.toLin'_apply, sub_mulVec]⟩) (by simpa [Matrix.rank] using hI2) z e hzI heI
    (by simpa [Matrix.toLin'_apply] using hAz) (by simpa [Matrix.toLin'_apply] using hAe) hz0 he0
  rw [LinearMap.det_toLin', hdet] at hd
  apply h2
  linear_combination hd

theorem exists_S3 (hK : Fintype.card K = 3) (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (hK2 : finrank K (LinearMap.ker (A - 1).mulVecLin) = 2)
    (hI2 : finrank K (LinearMap.range (A - 1).mulVecLin) = 2) (c0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) :
    ∃ S3 : Submodule K (Fin (2 + 2) → K), finrank K S3 ≤ 3 ∧ ∀ u, u ∉ S3 →
      u ∉ LinearMap.range (A - 1).mulVecLin → (A - 1) *ᵥ u ≠ 0 →
      (c0 ∈ LinearMap.range (A - 1).mulVecLin →
        c0 ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K))) ∧
      (c0 ∉ LinearMap.range (A - 1).mulVecLin →
        c0 ∉ LinearMap.range (A - 1).mulVecLin ⊔ Submodule.span K ({u} : Set (Fin (2 + 2) → K))) := by
  by_cases hcI : c0 ∈ LinearMap.range (A - 1).mulVecLin
  · refine ⟨(Submodule.span K ({c0} : Set (Fin (2 + 2) → K))).comap (A - 1).mulVecLin, ?_, ?_⟩
    · have h1 := finrank_comap_le_aux (A - 1).mulVecLin (Submodule.span K ({c0} : Set (Fin (2 + 2) → K)))
      have h2 : finrank K (Submodule.span K ({c0} : Set (Fin (2 + 2) → K))) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({c0} : Set (Fin (2 + 2) → K))
      omega
    · intro u hu _ hMu
      refine ⟨fun _ hmem => ?_, fun h => absurd hcI h⟩
      apply hu
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hmem
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply hc; rw [← hs, zero_smul]
      rw [Submodule.mem_span_singleton]
      refine ⟨s⁻¹, ?_⟩
      rw [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  · refine ⟨LinearMap.range (A - 1).mulVecLin ⊔ Submodule.span K ({c0} : Set (Fin (2 + 2) → K)), ?_, ?_⟩
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (A - 1).mulVecLin)
        (Submodule.span K ({c0} : Set (Fin (2 + 2) → K)))
      have h2 : finrank K (Submodule.span K ({c0} : Set (Fin (2 + 2) → K))) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({c0} : Set (Fin (2 + 2) → K))
      omega
    · intro u hu hu1 _
      refine ⟨fun h => absurd h hcI, fun _ hmem => ?_⟩
      apply hu
      obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.1 hmem
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hw
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply hcI
        rw [zero_smul] at hs
        rw [← hiw, ← hs, add_zero]; exact hi
      refine Submodule.mem_sup.2 ⟨-(s⁻¹ • i), ?_, s⁻¹ • c0, ?_, ?_⟩
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hi)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · have : c0 = i + s • u := by rw [← hiw, ← hs]
        rw [this, smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul]; abel

end CFSG.LeanEval.Ore.F3
