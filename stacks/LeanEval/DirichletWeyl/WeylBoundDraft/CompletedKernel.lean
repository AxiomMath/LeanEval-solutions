module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaNormalization
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CompletedKernel

open Complex
variable {q : ℕ} [NeZero q]

noncomputable def centralPoint (t : ℝ) : ℂ := 1 / 2 + I * (t : ℂ)

noncomputable def normalization (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.gammaFactor s

noncomputable def normalizedCompleted (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.completedLFunction s

theorem modulus_cpow_ne_zero (s : ℂ) : (q : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast NeZero.ne q))

theorem central_re (t : ℝ) : (centralPoint t).re = 1 / 2 := by simp [centralPoint]

theorem central_reflection (t : ℝ) : 1 - centralPoint t = centralPoint (-t) := by
  simp [centralPoint]
  ring

theorem central_conj (t : ℝ) : starRingEnd ℂ (centralPoint t) = centralPoint (-t) := by
  simp [centralPoint, map_ofNat]

theorem normalization_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    normalization χ s ≠ 0 :=
  mul_ne_zero (modulus_cpow_ne_zero _) (gammaFactor_ne_zero_of_re_pos χ hs)

theorem normalizedCompleted_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    normalizedCompleted χ s = normalization χ s * χ.LFunction s := by
  rw [normalizedCompleted, completedLFunction_eq_mul_gammaFactor χ hs, normalization]
  ring

theorem differentiable_normalizedCompleted (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Differentiable ℂ (normalizedCompleted χ) := by
  have hp : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const _).const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))
  exact hp.mul (DirichletCharacter.differentiable_completedLFunction hχ)

theorem normalizedCompleted_one_sub (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) :
    normalizedCompleted χ (1 - s) = χ.rootNumber * normalizedCompleted χ⁻¹ s := by
  rw [normalizedCompleted, hχ.completedLFunction_one_sub, normalizedCompleted]
  have hp : (q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2) =
      (q : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast NeZero.ne q)]
    congr 1
    ring
  calc
    _ = ((q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2)) *
        χ.rootNumber * χ⁻¹.completedLFunction s := by ring
    _ = _ := by rw [hp]; ring

noncomputable def kernel (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℂ :=
  normalizedCompleted χ (centralPoint t + z) / normalization χ (centralPoint t) * exp (z ^ 2)

noncomputable def centralRootFactor (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  χ.rootNumber * normalization χ⁻¹ (centralPoint (-t)) / normalization χ (centralPoint t)

theorem differentiable_kernel (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (kernel χ t) := by
  have hn := differentiable_normalizedCompleted χ hχ
  unfold kernel
  exact ((hn.comp ((differentiable_const _).add differentiable_id)).div_const _).mul
    ((differentiable_id.pow 2).cexp)

theorem kernel_zero (χ : DirichletCharacter ℂ q) (t : ℝ) :
    kernel χ t 0 = χ.LFunction (centralPoint t) := by
  have hs : 0 < (centralPoint t).re := by rw [central_re]; norm_num
  simp only [kernel, add_zero, zero_pow (by decide : 2 ≠ 0), exp_zero, mul_one]
  rw [normalizedCompleted_eq χ hs]
  exact mul_div_cancel_left₀ _ (normalization_ne_zero χ hs)

theorem kernel_right_expression (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ)
    (hz : 0 < (centralPoint t + z).re) :
    kernel χ t z = (q : ℂ) ^ (z / 2) *
      (χ.gammaFactor (centralPoint t + z) / χ.gammaFactor (centralPoint t)) *
      χ.LFunction (centralPoint t + z) * exp (z ^ 2) := by
  have hs : 0 < (centralPoint t).re := by rw [central_re]; norm_num
  rw [kernel, normalizedCompleted_eq χ hz, normalization, normalization]
  rw [add_div, Complex.cpow_add _ _ (by exact_mod_cast NeZero.ne q)]
  have hqpow := modulus_cpow_ne_zero (q := q) (centralPoint t / 2)
  field_simp [hqpow, gammaFactor_ne_zero_of_re_pos χ hs]

omit [NeZero q] in
theorem normalization_inv_conj (χ : DirichletCharacter ℂ q) (t : ℝ) :
    normalization χ⁻¹ (centralPoint (-t)) = starRingEnd ℂ (normalization χ (centralPoint t)) := by
  rw [normalization, normalization, map_mul, gammaFactor_inv, ← central_conj,
    gammaFactor_conj]
  congr 1
  simpa only [map_natCast, map_div₀, map_ofNat, conj_conj] using
    Complex.conj_cpow (q : ℂ) ((starRingEnd ℂ (centralPoint t)) / 2) (by
    change Complex.arg ((q : ℝ) : ℂ) ≠ Real.pi
    rw [Complex.arg_ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
    exact Real.pi_ne_zero.symm)

theorem norm_centralRootFactor (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    ‖centralRootFactor χ t‖ = 1 := by
  have hn := normalization_ne_zero χ (s := centralPoint t) (by rw [central_re]; norm_num)
  rw [centralRootFactor, norm_div, norm_mul, norm_rootNumber χ hχ,
    normalization_inv_conj, norm_conj, one_mul, div_self (norm_ne_zero_iff.mpr hn)]

theorem kernel_reflection (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (z : ℂ) :
    kernel χ t (-z) = centralRootFactor χ t * kernel χ⁻¹ (-t) z := by
  have hn := normalization_ne_zero χ⁻¹ (s := centralPoint (-t)) (by rw [central_re]; norm_num)
  have he : centralPoint t + -z = 1 - (centralPoint (-t) + z) := by
    rw [← central_reflection]
    ring
  rw [kernel, he, normalizedCompleted_one_sub χ hχ, centralRootFactor, kernel, neg_sq]
  field_simp

end DirichletWeylBound.CompletedKernel
