module

public import LeanEval.Ore.Sporadic.McL.Export

/-!
# McL: the exported class representatives, together with their permutation codes
(`Gp_classExportP` is `Gp_classExport` with the extra conclusion that the representative `k` has the
permutation code `(PWlit k)[1]`; the proof is that of `Gp_classExport`.)
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.LeanEval.Ore.Sporadic Equiv

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem Gp_classExportP : ∃ rep : Fin 23 → Gp, (∀ k, rep k ≠ 1) ∧ (∀ k, orderOf (rep k) = mclOrd k) ∧
    (∀ k, Nat.card (Subgroup.centralizer ({rep k} : Set Gp)) = mclCent k) ∧
    (∀ j k, j ≠ k → ¬ IsConj (rep j) (rep k)) ∧
    (∀ x : Gp, x = 1 ∨ ∃ k, IsConj (rep k) x) ∧
    (∀ k, ∃ x y : Gp, x * y * x⁻¹ * y⁻¹ = rep k) ∧
    (∀ k : Fin 23, (data.PWlit.getD k []).getD 1 0 = cd ((rep k : Gp) : Perm (Fin 275))) := by
  obtain ⟨τ0, h1, h2, h3, h4, h5, h6⟩ := export_of_certs mclFacts labInvOK_true coverOK_true
    TsOK_true fxOK_true repOK_all sumOK_true classOK_all pairOK_all dvd_all
  let τ : Fin 23 → Gp := τ0
  have g1 : ∀ k : Fin 23, τ k ≠ 1 := h1
  have g2 : ∀ k : Fin 23, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) = data.Nk k := h2
  have g3 : ∀ j k : Fin 23, j ≠ k → ¬ IsConj (τ j) (τ k) := h3
  have g4 : ∀ x : Gp, x = 1 ∨ ∃ k : Fin 23, IsConj (τ k) x := h4
  have g5 : ∀ k : Fin 23, ∃ x y : Gp, x * y * x⁻¹ * y⁻¹ = τ k := h5
  have g6 : ∀ k : Fin 23, ∀ e < data.pw,
      data.E.PR ((data.PWlit.getD k []).getD e 0) ((τ k).1 ^ e) := h6
  have hinj : ∀ {x y : ℕ} {σ : Equiv.Perm (Fin data.n)},
      data.E.PR x σ → data.E.PR y σ → x = y := by
    intro x y σ hx hy
    have hx' : x = cd σ := hx
    have hy' : y = cd σ := hy
    exact hx'.trans hy'.symm
  refine ⟨τ, g1, fun k => ?_, fun k => ?_, g3, g4, g5, fun k => ?_⟩
  · have hk : k.val < 23 := k.2
    have h := List.all_eq_true.1 ordOK_all k.val (List.mem_range.2 hk)
    rw [mclOrd_eq]
    unfold ordOK at h
    by_cases hp : data.ordL.getD k 1 < data.pw
    · simp only [hp, if_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rw [← Subgroup.orderOf_coe]
      refine orderOf_of_table hinj (τ k).1 k _ (g6 k) hp h.1 ?_ ?_
      · intro j hj0 hj
        rcases h.2 j hj with h' | h'
        · exact absurd h' (by omega)
        · exact h'
      · have : 0 < data.ordL.getD k 1 := by
          have := mclOrd_eq k
          fin_cases k <;> decide +kernel
        exact this
    · simp only [hp, if_false, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hmod, hmc⟩, hh⟩, hle⟩, hne⟩ := h
      have e2 : data.ordL.getD k 1 = 2 * (data.ordL.getD k 1 / 2) := by omega
      rw [e2, ← Subgroup.orderOf_coe]
      refine orderOf_of_table_double hinj (τ k).1 k _ (g6 k) hh hmc ?_ ?_ ?_
      · intro j hj0 hj _
        rcases hne j (by omega) with h' | h'
        · exact absurd h' (by omega)
        · exact h'
      · omega
      · have : 0 < data.ordL.getD k 1 / 2 := by
          fin_cases k <;> decide +kernel
        exact this
  · rw [g2 k]; exact (mclCent_eq k).symm
  · have := g6 k 1 (by decide)
    rw [pow_one] at this
    exact this

end CFSG.LeanEval.Ore.McLS
