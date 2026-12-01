module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeO.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Final

/-!
# The three corpus models (node `pw-lie-o`, helper `Models`)

`StatedProj (StatedOmega (StatedQuadOdd / Plus / Minus …))` has `q`-power width `≤ 544` given width
`≤ 32` of `SL_m(K)` (`m = n` for `B`, `m = n - 1` for `D`, `²D`).  Copy of `Width/Om/Stated.lean`
(`om_odd_commWidth`, …) with `om_powWidth_core` and `oslv_odd/plus/minus`.
-/

public section

namespace NikolovSegal.PowerWidth.OmPow

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Om NikolovSegal.Quasisimple.LargeField.O

variable {K : Type} [Field K] [Finite K]

theorem powWidthLE_statedProj {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι K))
    {q h : ℕ} (hH : PowWidthLE H q h) : PowWidthLE (StatedProj H) q h := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact (hH g).map (QuotientGroup.mk' _)

theorem om_odd_powWidth (q : ℕ) (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 32) :
    PowWidthLE (StatedOmega (StatedQuadOdd n K)) q 544 := by
  let M₀ : Matrix Unit Unit K := 1
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    have := odd_det_ne h2
    simpa [obr_M₀odd, M₀] using this
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (eXYZ n Unit) (Q₁ := StatedQuadOdd n K)
    (Q₂ := (Qf M₀ : (OI n Unit → K) → K)) (by
      intro v
      simp [Qf, StatedQuadOdd, eXYZ, vx, vy, vz, M₀, dotProduct, Matrix.mulVec, sq])
  have := OmPow.om_powWidth_core q M₀ hnd ⟨()⟩ hn hSL
    (fun l hl hlΩ => oslv_odd h2 hn hl hlΩ)
  rw [← statedOmega_Qf] at this
  exact PowWidthLE.of_mulEquiv φ.symm this

theorem om_plus_powWidth (q : ℕ) {n : ℕ} (hn : 4 ≤ n)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin (n - 1)) K) q 32) :
    PowWidthLE (StatedOmega (StatedQuadPlus n K)) q 544 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32 := hSL
  let M₀ : Matrix (Fin 2) (Fin 2) K := oslvMP K
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    simpa [obr_M₀plus, M₀, oslvMP] using (plus_det_ne (K := K))
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (ePlus m) (Q₁ := StatedQuadPlus (m + 1) K)
    (Q₂ := (Qf M₀ : (OI m (Fin 2) → K) → K)) (by
      intro v
      simp only [Qf, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, vx, vy, vz, M₀, oslvMP, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_castSucc]
      simp [ePlus])
  have := OmPow.om_powWidth_core q M₀ hnd ⟨0⟩ (by omega : 3 ≤ m) hSL
    (fun l hl hlΩ => oslv_plus (by omega : 3 ≤ m) hl hlΩ)
  rw [← statedOmega_Qf] at this
  exact PowWidthLE.of_mulEquiv φ.symm this

theorem om_minus_powWidth (q : ℕ) {n : ℕ} (hn : 4 ≤ n) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin (n - 1)) K) q 32) :
    PowWidthLE (StatedOmega (StatedQuadMinus n K b c)) q 544 := by
  let M₀ : Matrix (Fin 2) (Fin 2) K := oslvMM b c
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    simpa [obr_M₀minus, M₀, oslvMM] using minus_det_ne b c hirr
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (eXYZ (n - 1) (Fin 2)) (Q₁ := StatedQuadMinus n K b c)
    (Q₂ := (Qf M₀ : (OI (n - 1) (Fin 2) → K) → K)) (by
      intro v
      simp [Qf, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, eXYZ, vx, vy, vz, M₀, oslvMM, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two]
      ring)
  have := OmPow.om_powWidth_core q M₀ hnd ⟨0⟩ (by omega : 3 ≤ n - 1) hSL
    (fun l hl hlΩ => oslv_minus hirr (by omega : 3 ≤ n - 1) hl hlΩ)
  rw [← statedOmega_Qf] at this
  exact PowWidthLE.of_mulEquiv φ.symm this

end NikolovSegal.PowerWidth.OmPow
