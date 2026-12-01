module

import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SinhOuterPower
open Real

/-- The true outer-v width denominator absorbs any prescribed height power. -/
lemma saving {T Δ δ B : ℝ}(hT : 1≤T)(hΔ : 0<Δ)(hwidth : T^δ≤Δ)
    (N : ℕ)(hN : B+1≤δ*(N:ℝ)) :
    T/(1+Δ/2)^N≤(2:ℝ)^N*T^(-B) := by
  have hT0 : 0<T := by linarith only [hT]
  have hd : 0<1+Δ/2 := by positivity
  have hpow : T^(B+1)≤(2:ℝ)^N*(1+Δ/2)^N := by
    calc
      _ ≤ T^(δ*(N:ℝ)) := Real.rpow_le_rpow_of_exponent_le hT hN
      _ = (T^δ)^N := by rw [Real.rpow_mul hT0.le,Real.rpow_natCast]
      _ ≤ Δ^N := pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hwidth N
      _ ≤ (2*(1+Δ/2))^N := by gcongr;linarith only [hΔ]
      _ = _ := mul_pow _ _ _
  apply (div_le_iff₀ (pow_pos hd N)).mpr
  calc
    T = T^(-B)*T^(B+1) := by rw [←Real.rpow_add hT0];ring_nf;rw [Real.rpow_one]
    _ ≤ T^(-B)*((2:ℝ)^N*(1+Δ/2)^N) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hT0.le _)
    _ = _ := by ring

/-- Constants and derivative depth are chosen before the original conductor and height. -/
theorem exists_saving (γ δ L A : ℝ)(hγ : 0<γ)(hδ : 0<δ)(hL : 0≤L)(hA : 0≤A) :
    ∃N : ℕ,∀q T Δ : ℝ,0<q → 1≤T → 0<Δ → q^γ≤T → T^δ≤Δ →
      T/(1+Δ/2)^N*(q*T)^L≤(2:ℝ)^N*(q*T)^(-A) := by
  let B := (L+A)*(1+γ⁻¹)
  obtain ⟨N,hN⟩ := exists_nat_ge ((B+1)/δ)
  refine ⟨N,?_⟩
  intro q T Δ hq hT hΔ hhigh hwidth
  have hn : B+1≤δ*(N:ℝ) := by have hh := (div_le_iff₀ hδ).mp hN;linarith only [hh]
  calc
    _ ≤ ((2:ℝ)^N*T^(-B))*(q*T)^L :=
      mul_le_mul_of_nonneg_right (saving hT hΔ hwidth N hn) (Real.rpow_nonneg (by positivity) _)
    _ = (2:ℝ)^N*((q*T)^L*T^(-B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SmallXPowerAbsorption.absorb hq hT hγ hhigh hL hA) (by positivity)

end DirichletWeylBound.SinhOuterPower
