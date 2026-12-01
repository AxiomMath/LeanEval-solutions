module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselISmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIShortStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselIShortSmooth
open BesselI Complex MeasureTheory Set Filter Finset BesselTransformSmooth CoupledPlusMixedJets BesselISmooth
open scoped Topology ContDiff

lemma norm_falling_short_le {r : ℝ} (hr : r ∈ Set.Icc 0 (5/4)) (τ : ℝ) (k : ℕ) :
    ‖falling ((r : ℂ)+I*(τ : ℂ)) k‖ ≤ (k.factorial : ℝ)*(2+|τ|)^k := by
  induction k with
  | zero => simp [falling_zero]
  | succ k ih =>
    rw [falling_succ,norm_mul]
    have hb : ‖((r : ℂ)+I*(τ : ℂ))-(k : ℂ)‖ ≤ ((k : ℝ)+1)*(2+|τ|) := by
      have h := norm_sub_le ((r : ℂ)+I*(τ : ℂ)) (k : ℂ)
      have ha := norm_add_le (r : ℂ) (I*(τ : ℂ))
      simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hr.1,Complex.norm_natCast] at h ha
      nlinarith [hr.2,Nat.cast_nonneg (α := ℝ) k,abs_nonneg τ]
    calc
      _ ≤ ((k.factorial : ℝ)*(2+|τ|)^k)*(((k : ℝ)+1)*(2+|τ|)) := by gcongr
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]; ring

lemma norm_iteratedDeriv_I_short_le {r : ℝ} (hr : r ∈ Set.Icc 0 (5/4)) (τ : ℝ) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    x^k*‖iteratedDeriv k (besseli ((r : ℂ)+I*(τ : ℂ))) x‖ ≤
      derivativeConstant k * (‖BesselJ.normalization ((r : ℂ)+I*(τ : ℂ)) x‖*(Real.exp |x| *Real.pi))*(2+|τ|+x)^k := by
  let ν : ℂ := (r : ℂ)+I*(τ : ℂ)
  have hν : -(1/2 : ℝ) < ν.re := by dsimp [ν]; simp; linarith [hr.1]
  have hp : 0 ≤ ν.re := by simpa [ν] using hr.1
  rw [iteratedDeriv_besseli_eq hν k hx]
  calc
    _ ≤ ∑ j ∈ range (k+1), x^k*‖(k.choose j : ℂ)*jPrefactor ν j x*angularIntegral (k-j) ν x‖ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hx.le k)
    _ ≤ ∑ j ∈ range (k+1), ((k.choose j : ℝ)*(j.factorial : ℝ)) *
        ((‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(2+|τ|+x)^k) := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hpow : x^k/x^j = x^(k-j) := by rw [pow_sub₀ x hx.ne' hjk,div_eq_mul_inv]
      have hpowers : x^(k-j)*(2+|τ|)^j ≤ (2+|τ|+x)^k := by
        calc
          _ ≤ (2+|τ|+x)^(k-j)*(2+|τ|+x)^j := by
            exact mul_le_mul (pow_le_pow_left₀ hx.le (by linarith [abs_nonneg τ]) _)
              (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
          _ = _ := by rw [← pow_add,Nat.sub_add_cancel hjk]
      rw [norm_mul,norm_mul,Complex.norm_natCast,jPrefactor_eq _ _ hx,norm_mul,norm_div,
        norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
      calc
        _ ≤ x^k*((k.choose j : ℝ)*(((j.factorial : ℝ)*(2+|τ|)^j/x^j)*‖BesselJ.normalization ν x‖)*(Real.exp |x| *Real.pi)) := by
          gcongr
          · exact norm_falling_short_le hr τ j
          · exact norm_angularIntegral_le hp (k-j) x
        _ = ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*
            (x^(k-j)*(2+|τ|)^j) := by rw [← hpow]; ring
        _ ≤ ((k.choose j : ℝ)*(j.factorial : ℝ))*(‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(2+|τ|+x)^k :=
          mul_le_mul_of_nonneg_left hpowers (by positivity)
        _ = _ := by rw [abs_of_pos hx]; ring
    _ ≤ derivativeConstant k*((‖BesselJ.normalization ν x‖*(Real.exp |x| *Real.pi))*(2+|τ|+x)^k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold derivativeConstant; linarith) (by positivity)
    _ = _ := by ring

lemma exists_normalization_bound : ∃ C : ℝ, 0<C ∧ ∀ c t : ℝ, 0≤c → c≤5/4 →
    ∀ x : ℝ, 0<x → ‖BesselJ.normalization ((c:ℂ)+I*(t:ℂ)) x‖*Real.pi ≤
      C*x^c*Real.sqrt (Real.cosh (Real.pi*t)) := by
  obtain ⟨C,hC,hb⟩ := ShortGammaPolynomial.exists_inverse_bound
  refine ⟨C*Real.sqrt Real.pi,by positivity,?_⟩
  intro c t hc hc' x hx
  have hG := hb (c+1/2) t (by constructor <;> linarith)
  have he : (c:ℂ)+I*(t:ℂ)+1/2=((c+1/2:ℝ):ℂ)+I*(t:ℂ) := by push_cast;ring
  rw [BesselJ.normalization,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _ = ((x/2)^c/Real.sqrt Real.pi)*‖Gamma (((c+1/2:ℝ):ℂ)+I*(t:ℂ))‖⁻¹*Real.pi := by ring
    _ ≤ (x^c/Real.sqrt Real.pi)*(C*Real.sqrt (Real.cosh (Real.pi*t)))*Real.pi := by
      gcongr
      · linarith
    _ = _ := by
      have hpi : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq := Real.sq_sqrt Real.pi_pos.le
      field_simp
      nlinarith [hsq]

lemma exists_derivative_bound (k : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ c t : ℝ,
    0≤c → c≤5/4 → ∀ x : ℝ, 0<x →
    x^k*‖iteratedDeriv k (besseli ((c:ℂ)+I*(t:ℂ))) x‖ ≤
      C*Real.exp x*x^c*Real.sqrt (Real.cosh (Real.pi*t))*(2+|t|+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_normalization_bound
  refine ⟨derivativeConstant k*C,mul_pos (derivativeConstant_pos k) hC,?_⟩
  intro c t hc hc' x hx
  have h := norm_iteratedDeriv_I_short_le ⟨hc,hc'⟩ t k hx
  rw [abs_of_pos hx] at h
  apply h.trans
  calc
    _ = derivativeConstant k*((‖BesselJ.normalization ((c:ℂ)+I*(t:ℂ)) x‖*Real.pi)*Real.exp x)*(2+|t|+x)^k := by ring
    _ ≤ derivativeConstant k*((C*x^c*Real.sqrt (Real.cosh (Real.pi*t)))*Real.exp x)*(2+|t|+x)^k := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb c t hc hc' x hx)
          (Real.exp_pos _).le) (derivativeConstant_pos k).le) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.BesselIShortSmooth
