module

public import LeanEval.Ore.Lie.GLFactor.WeakSmall3
public import LeanEval.Ore.Lie.GLFactor.SiegelTransv

/-!
# `glf_siegel_nt` for `q ∈ {2, 3}`: Siegel-regular cyclic factorisations from the glcore masters
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K] [Finite K]

/-- a cyclic factorisation with `f` coprime to its reverse gives the Siegel-regular `D C⁻¹` form -/
theorem siegel_of_cycfact {f : K[X]} {A : Matrix (Fin n) (Fin n) K}
    (hdet : IsUnit A.det) (hf : GLCore.CycFact f A) (hcop : IsCoprime f f.reverse) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      A = (D : Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨s, g, hs, hAs⟩ := GLCore.cycFact_conj_form hdet hf
  have h0 : f.coeff 0 ≠ 0 := by
    intro h
    have hd := Matrix.isUnits_det_units s
    rw [Matrix.det_eq_sign_charpoly_coeff, hs.1, h, mul_zero] at hd
    exact not_isUnit_zero hd
  have hreg := GLCore.siegelReg_of_coprime hs h0 hcop
  exact ⟨s, g * s * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, hreg, GLCore.siegelRegular_transpose hs hreg, hAs⟩

/-- `q = 2`, Good classes. -/
theorem siegel_nt_two (hK : Nat.card K = 2) (hn : 3 ≤ n) (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det = 1) (hG : GLCore.Good2 P) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      P = (D : Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have h2 : (2 : K) = 0 := GLCore.two_eq_zero_of_card_two hK
  have h2' : ((2 : ℕ) : K[X]) = 0 := by
    have := GLCore.polyC_two_zero (K := K) h2
    simpa using this
  have hu : IsUnit P.det := by rw [hdet]; exact isUnit_one
  rcases Nat.lt_or_ge (n % 3) 1 with h0 | h0
  · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a := ⟨n / 3, by omega⟩
    have hf := GLCore.master_two hK a 0 1 (Or.inl ⟨rfl, rfl, by omega⟩) P hdet hG
    exact siegel_of_cycfact hu hf (WF.cop_rev_2_A_one (by exact_mod_cast h2') a)
  · rcases Nat.lt_or_ge (n % 3) 2 with h1 | h1
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 4 := ⟨(n - 4) / 3, by omega⟩
      have hf := GLCore.master_two hK a 4 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_2_A_B (by exact_mod_cast h2') a)
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 5 := ⟨(n - 5) / 3, by omega⟩
      have hf := GLCore.master_two hK a 5 _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_2_A_C (by exact_mod_cast h2') a)

/-- `q = 3`, Good classes. -/
theorem siegel_nt_three (hK : Nat.card K = 3) (hn : 3 ≤ n) (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det = 1) (hG : GLCore.Good3 P) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      P = (D : Matrix (Fin n) (Fin n) K) * ((C⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  have hu : IsUnit P.det := by rw [hdet]; exact isUnit_one
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 4 := ⟨(n - 4) / 2, by obtain ⟨k, hk⟩ := hev; omega⟩
    rcases Nat.even_or_odd b with hb | hb
    · have hf := WF.master_three_gen' hK (r := (X ^ 4 + X ^ 3 - X + 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_q4p h3') (by compute_degree!)
        (by norm_num) (fun S h g => WF.base_q4p hK S h g) b P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_3_phi_q4p h3' b)
    · have hf := WF.master_three_gen' hK (r := (X ^ 4 - X - 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_psim h3') (by compute_degree!)
        (by norm_num) (fun S h g => WF.base_psim hK S h g) b P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_3_phi_psim h3' b)
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 3 := ⟨(n - 3) / 2, by obtain ⟨k, hk⟩ := hodd; omega⟩
    rcases Nat.even_or_odd b with hb | hb
    · have hf := GLCore.master_three_odd_cubic hK b P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_3_phi_chi h3' b)
    · have hf := WF.master_three_gen' hK (r := (X ^ 3 - X + 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_chim h3') (by compute_degree!)
        (le_refl 3) (fun S h g => WF.base_chim hK S h g) b P hdet hG
      exact siegel_of_cycfact hu hf (WF.cop_rev_3_phi_chim h3' b)

end CFSG.LeanEval.Ore
