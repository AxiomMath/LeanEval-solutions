module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StationaryHParameters
open Real

/-- A residue real part between zero and one costs at most twice the scale. -/
theorem power_le_twice {x a : ℝ} (hx : 1/2 ≤ x) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    x^a ≤ 2*x := by
  by_cases h1 : 1 ≤ x
  · exact (Real.rpow_le_self_of_one_le h1 ha1).trans (by linarith)
  · exact (Real.rpow_le_one (by linarith) (by linarith) ha).trans (by linarith)

/-- Every principal real-part product is controlled by the full physical scale product. -/
theorem product_bound {v a : Fin 4 → ℝ} (hv : ∀ i, 1/2 ≤ v i)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    (∏ i, (v i)^(a i)) ≤ 16*∏ i, v i := by
  calc
    _ ≤ ∏ i, 2*v i := Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (by linarith [hv i]) _)
      (fun i _ => power_le_twice (hv i) (ha i) (ha1 i))
    _ = _ := by rw [Finset.prod_mul_distrib]; norm_num

/-- Exact square-root cancellation of conductor in the stationary nonprincipal contribution. -/
theorem nonprincipal_bound {Q H S L δ e : ℝ} (hQ : 1 ≤ Q) (hH : 0 < H) (hS : 0 < S)
    (hδ : 0 ≤ δ) (hSQ : S*Q ≤ 64*H^2) (hSup : S ≤ Q^(4*L)) :
    S^(1/2+δ)*Q^(1/2+e)/H ≤ 8*Q^(4*L*δ+e) := by
  have hQ0 : 0 < Q := by linarith
  have hroot : Real.sqrt S*Real.sqrt Q ≤ 8*H := by
    rw [← Real.sqrt_mul hS.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hSQ]⟩
  have hsmall : S^δ ≤ Q^(4*L*δ) := by
    calc
      _ ≤ (Q^(4*L))^δ := Real.rpow_le_rpow hS.le hSup hδ
      _ = _ := by rw [← Real.rpow_mul hQ0.le]
  calc
    _ = (Real.sqrt S*Real.sqrt Q/H)*S^δ*Q^e := by
      rw [Real.rpow_add hS,Real.rpow_add hQ0,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
      ring
    _ ≤ 8*Q^(4*L*δ)*Q^e := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hQ0.le _)
      apply mul_le_mul (by exact (div_le_iff₀ hH).mpr hroot) hsmall (Real.rpow_nonneg hS.le _) (by norm_num)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hQ0]

/-- All small parameters are selected before the physical data. -/
theorem exists_parameters {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ c δ η e : ℝ, 0 < c ∧ c < 1/2 ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      0 < η ∧ η ≤ 1 ∧ 0 < e ∧ e ≤ 1 ∧ η+c+e ≤ ε ∧ 4*L*δ+e ≤ ε := by
  let a := min (1/4:ℝ) (ε/(4*L+4))
  have hd : 0 < 4*L+4 := by positivity
  have ha : 0 < a := lt_min (by norm_num) (div_pos hε hd)
  have ha1 : a ≤ 1/4 := min_le_left _ _
  have hae : a*(4*L+4) ≤ ε := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨a,a,a,a,ha,by linarith,ha,by linarith,ha,by linarith,ha,by linarith,?_,?_⟩ <;> nlinarith

end DirichletWeylBound.StationaryHParameters
