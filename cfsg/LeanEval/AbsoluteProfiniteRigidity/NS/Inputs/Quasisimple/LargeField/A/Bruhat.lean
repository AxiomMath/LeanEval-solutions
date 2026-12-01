module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.BruhatAux

/-!
# Node `lf-A5a`: `SL_n(K) = U₋ U₊ U₋ U₊` (row reduction), and conjugation symmetry
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

/-- `SL_n(K) = (U₋U₊)^8` (bounded alternating product; Bruhat decomposition `g = b₁ ṁ b₂`,
`ṁ` monomial = product of two involutive signed permutations (each in `U₊U₋U₊`) times a diagonal,
and a diagonal matrix of `SL_n` is a product of two "pair" tori, each in `U₊U₋U₊U₋`). -/
theorem sl_eq_prod (n : ℕ) (K : Type) [Field K] (g : SL n K) :
    ∃ a b : Fin 8 → SL n K, (∀ i, a i ∈ Uminus n K) ∧ (∀ i, b i ∈ Uplus n K) ∧
      g = prodFin fun i => a i * b i := by
  obtain ⟨u₁, hu₁, σ₁, σ₂, hs₁, hs₂, u₂, hu₂, α, hα, e⟩ := sl_decomp g
  obtain ⟨c, hc, hT⟩ := torus_prod α hα
  set c1 : Fin n → K := 1 with hc1
  set cm : Fin n → K := fun a => -c a with hcm
  refine ⟨![1, Ysl σ₁ (fun a => -(c1 a)⁻¹), Ysl σ₂ (fun a => -(c1 a)⁻¹),
      Ysl (sigA n) (fun a => -(cm a)⁻¹), Ysl (sigA n) (fun a => -(c1 a)⁻¹),
      Ysl (sigB n) (fun a => -(cm a)⁻¹), Ysl (sigB n) (fun a => -(c1 a)⁻¹), 1],
    ![u₁ * Xsl σ₁ c1, Xsl σ₁ c1 * Xsl σ₂ c1, Xsl σ₂ c1 * u₂ * Xsl (sigA n) cm,
      Xsl (sigA n) cm * Xsl (sigA n) c1, Xsl (sigA n) c1 * Xsl (sigB n) cm,
      Xsl (sigB n) cm * Xsl (sigB n) c1, Xsl (sigB n) c1, 1], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Ysl_mem, Subgroup.one_mem]
  · intro i
    fin_cases i
    · exact mul_mem hu₁ (Xsl_mem _)
    · exact mul_mem (Xsl_mem _) (Xsl_mem _)
    · exact mul_mem (mul_mem (Xsl_mem _) hu₂) (Xsl_mem _)
    · exact mul_mem (Xsl_mem _) (Xsl_mem _)
    · exact mul_mem (Xsl_mem _) (Xsl_mem _)
    · exact mul_mem (Xsl_mem _) (Xsl_mem _)
    · exact Xsl_mem _
    · exact Subgroup.one_mem _
  · rw [e, hT]
    simp [prodFin, List.ofFn_succ, Wsl, mul_assoc]


/-- `conj(wAnti)` maps `U₊` onto `U₋`. -/
theorem wAnti_conj_Uplus (n : ℕ) (K : Type) [Field K] :
    (Uplus n K).map (MulAut.conj (wAnti n K)).toMonoidHom = Uminus n K := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact conj_wAnti_Uplus g hg
  · intro hx
    refine ⟨MulAut.conj (wAnti n K)⁻¹ x, conj_wAnti_inv_Uminus x hx, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    group

end NikolovSegal.Quasisimple.LargeField.A
