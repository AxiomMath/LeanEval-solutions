module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.UnipotentSplit
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sourour
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Transvection

/-!
# Theorem W: `SL_n(F)` modulo the centre has commutator width ≤ 8 (node `w-psl`)

`n ≥ 3`, `A ∈ SL_n(F)` not scalar. Sourour (`β = γ = 1`): `A = P L U P⁻¹`, `L, U` unitriangular; each is
a product of four commutators (`isCommProd_four_of_unipotent`).
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {K : Type*} [Field K]

/-- **Theorem W.** -/
theorem sl_isCommProd_eight {n : ℕ} (hn : 3 ≤ n) (A : SpecialLinearGroup (Fin n) K)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1) : IsCommProd 8 A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hPLU⟩ := sourour m (A : Matrix (Fin (m+1)) (Fin (m+1)) K)
    (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) (Or.inr hA)
    (by simp [A.2])
  have hLn : IsNilpotent (L - 1) := by
    refine isNilpotent_of_lowerTriangular_diag_zero ?_ (fun i => by simp [hLd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hL hij, one_apply_ne this]
  have hUn : IsNilpotent (U - 1) := by
    refine isNilpotent_of_upperTriangular_diag_zero ?_ (fun i => by simp [hUd i])
    intro i j hij
    have : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hU hij, one_apply_ne this]
  let Ls : SpecialLinearGroup (Fin (m+1)) K := ⟨L, by
    have := det_one_add_of_isNilpotent (L - 1) hLn
    simpa using this⟩
  let Us : SpecialLinearGroup (Fin (m+1)) K := ⟨U, by
    have := det_one_add_of_isNilpotent (U - 1) hUn
    simpa using this⟩
  have hcard : 3 ≤ Fintype.card (Fin (m+1)) := by simpa using hn
  have h4L := isCommProd_four_of_unipotent hcard Ls hLn
  have h4U := isCommProd_four_of_unipotent hcard Us hUn
  have : A = slConj P (Ls * Us) := by
    apply Subtype.ext
    rw [slConj_coe]
    have h1 : ((Ls * Us : SpecialLinearGroup (Fin (m+1)) K) : Matrix (Fin (m+1)) (Fin (m+1)) K) =
        L * U := rfl
    rw [h1]
    exact hPLU
  rw [this]
  exact isCommProd_slConj (h4L.mul h4U) P

/-- **Theorem W′ (all elements).** For `n ≥ 3` every element of `SL_n(F)` is a product of 16
commutators: a scalar `ω` is `X · (X⁻¹ ω)` with `X` a non-scalar transvection. -/
theorem sl_isCommProd_sixteen {n : ℕ} (hn : 3 ≤ n) (A : SpecialLinearGroup (Fin n) K) :
    IsCommProd 16 A := by
  by_cases hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1
  · exact (sl_isCommProd_eight hn A hA).mono (by norm_num)
  · push Not at hA
    obtain ⟨c, hc⟩ := hA
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let X := trSL i j hij (1 : K)
    have hX : ∀ d : K, (X : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have := congrFun (congrFun hd i) j
      simp [X, trSL_coe, hij, Matrix.one_apply_ne hij] at this
    have hY : ∀ d : K, ((X⁻¹ * A : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      intro d hd
      have hXA : (X : Matrix (Fin n) (Fin n) K) *
          ((X⁻¹ * A : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (A : Matrix (Fin n) (Fin n) K) :=
        congrArg (fun g : SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K))
          (mul_inv_cancel_left X A)
      rw [hd, hc] at hXA
      rw [Matrix.mul_smul, Matrix.mul_one] at hXA
      have hd0 : d ≠ 0 := by
        rintro rfl
        have hc0 : c = 0 := by
          have := congrFun (congrFun hXA i) i
          simpa using this.symm
        have hdet := A.2
        rw [hc, hc0, zero_smul] at hdet
        haveI : Nonempty (Fin n) := ⟨i⟩
        exact zero_ne_one ((Matrix.det_zero (n := Fin n) (R := K)).symm.trans hdet)
      apply hX (c * d⁻¹)
      calc (X : Matrix (Fin n) (Fin n) K) = d⁻¹ • (d • (X : Matrix (Fin n) (Fin n) K)) := by
            rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
        _ = d⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K)) := by rw [hXA]
        _ = (c * d⁻¹) • (1 : Matrix (Fin n) (Fin n) K) := by rw [smul_smul, mul_comm]
    have h1 := sl_isCommProd_eight hn X hX
    have h2 := sl_isCommProd_eight hn _ hY
    have : A = X * (X⁻¹ * A) := by simp
    rw [this]
    exact h1.mul h2

end NikolovSegal.Quasisimple.Width
