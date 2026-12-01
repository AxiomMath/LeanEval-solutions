module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLValueGrowth
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CharacterHorizontalReciprocal
open Complex Real

/-- The genuine character 3-4-1 product estimate gives an integrable singularity in horizontal distance. -/
lemma exists_bound (q : ℕ+) (χ : DirichletCharacter ℂ q) : ∃ M : ℝ, 1≤M ∧
    ∀ x t : ℝ, 0<x → x≤1 → 1≤|t| →
      ‖(χ.LFunction (1+(x:ℂ)+I*(t:ℂ)))⁻¹‖≤M*x^(-(3/4:ℝ))*(1+|t|) := by
  obtain ⟨C,hC,hc,_⟩ := PeriodicLValueGrowth.exists_real_and_double_bound q (1 : DirichletCharacter ℂ q)
  obtain ⟨D,hD,_,hd⟩ := PeriodicLValueGrowth.exists_real_and_double_bound q (χ^2 : DirichletCharacter ℂ q)
  let M : ℝ := C+D+1
  have hM : 1≤M := by dsimp [M]; linarith
  refine ⟨M,hM,?_⟩
  intro x t hx hx1 ht
  let A := ‖DirichletCharacter.LFunctionTrivChar q (1+(x:ℂ))‖
  let B := ‖χ.LFunction (1+(x:ℂ)+I*(t:ℂ))‖
  let E := ‖(χ^2).LFunction (1+(x:ℂ)+2*I*(t:ℂ))‖
  have hp : 1≤A^3*B^4*E := by
    simpa only [norm_mul,norm_pow] using χ.norm_LFunction_product_ge_one hx t
  have hB : 0<B := by
    have hb : 0≤B := norm_nonneg _
    by_contra hn
    have hz : B=0 := by linarith
    norm_num [hz] at hp
  have hr : (B⁻¹)^4≤A^3*E := by
    rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos hB 4)]
    nlinarith [hp]
  have hA : A≤M/x := (hc x hx hx1).trans (by apply div_le_div_of_nonneg_right _ hx.le; dsimp [M]; linarith)
  have hE : E≤M*(1+|t|)^2 := (hd x t hx.le hx1 ht).trans (by gcongr; dsimp [M]; linarith)
  have hpow : (x^(-(3/4:ℝ)))^(4:ℕ)=x⁻¹^3 := by
    rw [←Real.rpow_mul_natCast hx.le]
    norm_num
  rw [norm_inv]
  change B⁻¹≤_
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
  calc
    _ ≤ A^3*E := hr
    _ ≤ (M/x)^3*(M*(1+|t|)^2) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 3) hE (norm_nonneg _) (by positivity)
    _ ≤ (M/x)^3*(M*(1+|t|)^4) := by
      gcongr
      · linarith [abs_nonneg t]
      · norm_num
    _ = (M*x^(-(3/4:ℝ))*(1+|t|))^4 := by
      rw [mul_pow,mul_pow,hpow]
      ring

end DirichletWeylBound.CharacterHorizontalReciprocal
