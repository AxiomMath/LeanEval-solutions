module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.BaseUni
public import LeanEval.Ore.Lie.POmegaMinus.Frame.SL2Normal

/-!
# (B1) Base case: every non-scalar `g ∈ Ω⁻₄` is `IsoG`-conjugate to `zlow · zup`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

theorem lowUp_eq (K : Type) [Field K] [Finite K] (b c : K) [Fact (Irreducible (Base.fp b c))]
    (s t : Base.F b c) :
    ((Base.Nlow b c s * Base.Nup b c t : SpecialLinearGroup (Fin 2) (Base.F b c)) :
      Matrix (Fin 2) (Fin 2) (Base.F b c)) = lowUp s t := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Base.Nlow, Base.Nup, lowUp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem exists_wvec (K : Type) [Field K] [Finite K] (b c : K) [Fact (Irreducible (Base.fp b c))]
    (p : Base.F b c) : ∃ z0 z1 : K, Base.wv b c z0 z1 = p := by
  obtain ⟨a, d, rfl⟩ := Base.exists_coord b c p
  refine ⟨a, -d, ?_⟩
  simp [Base.wv]

/-- **(B1)** -/
theorem base_zlow_zup (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (g : GL (Idx 1) K) (hg : g ∈ OmegaM 1 K b c)
    (hgZ : g ∉ StatedScalars (Idx 1) K) :
    ∃ k ∈ IsoG (Q 1 K b c), ∃ (w1 w2 : Idx (0 + 1) → K)
      (h1 : w1 (.inl 0) = 0 ∧ w1 (.inr (.inl 0)) = 0) (h2 : w2 (.inl 0) = 0 ∧ w2 (.inr (.inl 0)) = 0),
      k * g * k⁻¹ = zlow b c w1 h1 * zup b c w2 h2 := by
  haveI : Fact (Irreducible (Base.fp b c)) := ⟨Base.fp_irr b c hbc⟩
  obtain ⟨A, rfl⟩ := Base.omega_le_range b c hg
  have hns : (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 0 1 ≠ 0 ∨
      (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 1 0 ≠ 0 ∨
      (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 0 0 ≠ (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 1 1 := by
    by_contra h
    exact hgZ (by rw [Base.rho_scalar b c A h]; exact Subgroup.one_mem _)
  have hns' : ¬((A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 0 1 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 1 0 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 0 0 = (A : Matrix (Fin 2) (Fin 2) (Base.F b c)) 1 1) := by
    rintro ⟨h1, h2, h3⟩
    rcases hns with h | h | h
    · exact h h1
    · exact h h2
    · exact h h3
  obtain ⟨X, s, t, hX⟩ := exists_conj_lowUp A hns'
  have hAX : A * X = X * (Base.Nlow b c s * Base.Nup b c t) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, lowUp_eq]
    exact hX
  have hconj : X⁻¹ * A * X = Base.Nlow b c s * Base.Nup b c t := by
    rw [mul_assoc, hAX]; group
  obtain ⟨z0, z1, hz⟩ := exists_wvec K b c (Base.sg b c s)
  obtain ⟨y0, y1, hy⟩ := exists_wvec K b c (-t)
  refine ⟨Base.rho b c X⁻¹, ?_, Base.wvec z0 z1, Base.wvec y0 y1, Base.wvec_supp z0 z1,
    Base.wvec_supp y0 y1, ?_⟩
  · rw [← isometryCore_eq_isoG]; exact Base.rho_mem_iso b c _
  · have e : Base.rho b c X⁻¹ * Base.rho b c A * (Base.rho b c X⁻¹)⁻¹ =
        Base.rho b c (X⁻¹ * A * X) := by simp [map_mul, map_inv]
    rw [e, hconj, map_mul, Base.rho_Nlow b c s z0 z1 hz, Base.rho_Nup b c t y0 y1 hy]

end CFSG.LeanEval.Ore.OmegaMinus
