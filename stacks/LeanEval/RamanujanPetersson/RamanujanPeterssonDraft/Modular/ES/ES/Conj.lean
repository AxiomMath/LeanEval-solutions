module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.W10Basis

set_option maxSynthPendingDepth 3

/-!
# Complex conjugation of coefficients commutes with `algAct`

`ξ` has rational coefficients and integer matrices, so `algAct ξ` commutes with
`P ↦ P.map conj`. Hence `W10` is stable under this map.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- Coefficientwise complex conjugation. -/
def conjPoly (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)

theorem polyAct_conj (M : Mat2) (P : ℂ[X]) : polyAct M (conjPoly P) = conjPoly (polyAct M P) := by
  simp only [conjPoly, polyAct, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, map_intCast,
    Polynomial.map_X, Polynomial.coeff_map, Polynomial.map_intCast]

theorem algAct_conj (ξ : HeckeAlg) (P : ℂ[X]) : algAct ξ (conjPoly P) = conjPoly (algAct ξ P) := by
  simp only [algAct, LinearMap.sum_apply, LinearMap.smul_apply, conjPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have := polyAct_conj M P
  simp only [conjPoly] at this
  rw [this]
  simp [Polynomial.smul_eq_C_mul, Polynomial.map_mul]

theorem conjPoly_mem_W10 {P : ℂ[X]} (hP : P ∈ W10) : conjPoly P ∈ W10 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1' : P ∈ V10 := h1
    simp only [V10, Polynomial.mem_degreeLT] at h1'
    show conjPoly P ∈ V10
    simp only [V10, Polynomial.mem_degreeLT, conjPoly, Polynomial.degree_map]
    exact h1'
  · have := LinearMap.mem_ker.mp h2
    show conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]
  · have := LinearMap.mem_ker.mp h3
    show conjPoly P ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, algAct_conj, this]
    simp [conjPoly]

end RamanujanPetersson
