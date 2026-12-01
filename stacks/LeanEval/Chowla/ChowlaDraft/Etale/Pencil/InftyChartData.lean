module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveAt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The chart-algebra datum at `H_∞` (interface between and)

`InftyChartAlgData` is the interface between the pure-algebra half of the construction of SNC charts
at `H_∞` (`InftyChartAlg.lean`, which produces the datum) and the geometric half
(`InftyChart.lean`, which turns it into a `PencilChartPre`).  It is the analogue for the chart
`D₊(x_i) = Spec B[y_j : j ≠ i]` (`i ≠ 0`) of `AffineChartAlgData`.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

variable {k : Type u} [Field k] {f g : k[X]} {t : ℕ}

/-- The coordinate `y₀ = x₀ / x_i` of the chart `D₊(x_i)`, `i ≠ 0`. -/
def chartY0 (i : Fin (t + 1)) (hi : i ≠ 0) (R : Type*) [CommRing R] :
    MvPolynomial {j : Fin (t + 1) // j ≠ i} R :=
  MvPolynomial.X ⟨0, hi.symm⟩

/-- Algebraic data of an SNC chart at a point `P` of the chart `D₊(x_i) = Spec B[y]` (`i ≠ 0`) over the good
open `V`: with `R = B_b` (`D(b) ⊆ V`, `b ∉ P ∩ B`) and `τ : R[z_1..z_t] ≃ R[y]` a change of variables with
`τ(z_{i0}) = y₀`, the dehomogenised norm `N_i = N^h(x_i := 1)` is `u₀ · ∏_{l∈K} τ(z_l)^{m_l}` (`m_l ≥ 1` on
`K`, `i0 ∉ K`), and `u₀ · ∏_{l ∉ K, l ≠ i0} τ(z_l)` does not vanish at (a prime `Q` over) `P`. -/
structure InftyChartAlgData (V : (pencilBase k).Opens) (i : Fin (t + 1)) (hi : i ≠ 0)
    (P : PrimeSpectrum (ChartPoly k t i)) where
  b : BaseRing k
  hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (ChartPoly k t i))
  hbV : ∀ p : PrimeSpectrum (BaseRing k), b ∉ p.asIdeal → p ∈ V
  τ : MvPolynomial (Fin t) (Localization.Away b) ≃ₐ[Localization.Away b]
    MvPolynomial {j : Fin (t + 1) // j ≠ i} (Localization.Away b)
  i0 : Fin t
  hτ_i0 : τ (MvPolynomial.X i0) = chartY0 i hi _
  K : Finset (Fin t)
  m : Fin t → ℕ
  hm : ∀ l ∈ K, 1 ≤ m l
  hi0K : i0 ∉ K
  u₀ : MvPolynomial {j : Fin (t + 1) // j ≠ i} (Localization.Away b)
  hN : MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b))
      (dehomAt (BaseRing k) t i (pencilNormHom k f g t)) = u₀ * τ (∏ l ∈ K, MvPolynomial.X l ^ m l)
  Q : PrimeSpectrum (MvPolynomial {j : Fin (t + 1) // j ≠ i} (Localization.Away b))
  hQ : Q.asIdeal.comap (MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b))) = P.asIdeal
  hQa : u₀ * τ (∏ l ∈ (Finset.univ \ K).erase i0, MvPolynomial.X l) ∉ Q.asIdeal

end ChowlaDraft.Pencil
