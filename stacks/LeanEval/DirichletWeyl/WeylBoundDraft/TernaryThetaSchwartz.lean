module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaZGaussian
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPartialDerivatives

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaSchwartz
open UpperHalfPlane TernaryThetaCoordinates TernaryThetaMajorant TernaryThetaPartialDerivatives
open scoped SchwartzMap Topology

lemma gaussian_weight_bound {a : ℝ} (ha : 0<a) (k : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀x : ℝ,(1+|x|)^k*Real.exp (-a*x^2)≤C := by
  have hm (j : ℕ) : ∃C : ℝ,0≤C ∧ ∀x : ℝ,|x|^j*Real.exp (-a*x^2)≤C := by
    let f : ZeroAtInftyContinuousMap ℝ ℝ :=
      ⟨⟨fun x => |x|^j*Real.exp (-a*x^2),by fun_prop⟩,
        by simpa only [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (j:ℝ)⟩
    exact ⟨‖f.toBCF‖,norm_nonneg _,fun x => (le_abs_self _).trans (f.toBCF.norm_coe_le_norm x)⟩
  obtain ⟨C0,hC0,h0⟩ := hm 0
  obtain ⟨Ck,hCk,hk⟩ := hm k
  refine ⟨2^(k-1)*(C0+Ck),by positivity,?_⟩
  intro x
  have h := mul_le_mul_of_nonneg_right (add_pow_le (by norm_num : 0≤(1:ℝ)) (abs_nonneg x) k)
    (Real.exp_pos (-a*x^2)).le
  have h0' : Real.exp (-a*x^2)≤C0 := by simpa only [pow_zero,one_mul] using h0 x
  calc
    _ ≤ 2^(k-1)*(Real.exp (-a*x^2)+|x|^k*Real.exp (-a*x^2)) := by
      refine h.trans_eq ?_
      rw [one_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0' (hk x)) (by positivity)

/-- A smooth temperate exponent with an actual coercive negative quadratic bound gives a Schwartz Gaussian. -/
def of_temperate_exponent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (hf : f.HasTemperateGrowth) {a : ℝ} (ha : 0<a)
    (hneg : ∀x,f x≤-a*‖x‖^2) : 𝓢(E,ℝ) where
  toFun x := Real.exp (f x)
  smooth' := Real.contDiff_exp.comp hf.1
  decay' m n := by
    obtain ⟨k,C,hC,h⟩ := hf.norm_iteratedFDeriv_le_uniform n
    let A := max 1 C
    have hA : 1≤A := le_max_left _ _
    have hA0 : 0≤A := le_trans zero_le_one hA
    obtain ⟨B,hB,hbound⟩ := gaussian_weight_bound ha (m+k*n)
    refine ⟨(n.factorial:ℝ)*A^n*B,?_⟩
    intro x
    let D := A*(1+‖x‖)^k
    have hD : 1≤D := one_le_mul_of_one_le_of_one_le hA
      (one_le_pow₀ (by linarith [norm_nonneg x] : 1≤1+‖x‖))
    have hj (i : ℕ) (hi : 1 ≤ i) (hin : i≤n) : ‖iteratedFDeriv ℝ i f x‖≤D^i := by
      have hle : ‖iteratedFDeriv ℝ i f x‖≤D :=
        (h i hin x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
      exact hle.trans (le_self_pow₀ hD (by omega))
    have he := norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1
      (n:=n) (by simp) x (C:=Real.exp (f x)) (D:=D)
      (fun i _ => (TernaryThetaZGaussian.norm_exp_jet i (f x)).le) hj
    have hexp := Real.exp_le_exp.mpr (hneg x)
    have hp : ‖x‖^m≤(1+‖x‖)^m := pow_le_pow_left₀ (norm_nonneg _) (by linarith) m
    calc
      _ ≤ (1+‖x‖)^m*((n.factorial:ℝ)*Real.exp (-a*‖x‖^2)*D^n) :=
        mul_le_mul hp (he.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = (n.factorial:ℝ)*A^n*((1+‖x‖)^(m+k*n)*Real.exp (-a*‖x‖^2)) := by
        dsimp [D]
        rw [mul_pow,←pow_mul,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [abs_of_nonneg (norm_nonneg x)] using hbound ‖x‖) (by positivity)

lemma majorant_temperate (z : ℍ) : (fun w : Fin 3→ℝ => majorant z w).HasTemperateGrowth := by
  have h0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 0).hasTemperateGrowth
  have h1 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 1).hasTemperateGrowth
  have h2 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).hasTemperateGrowth
  simp_rw [majorant_coordinates,div_eq_mul_inv]
  exact ((h0.sub ((Function.HasTemperateGrowth.const z.re).mul h2)).pow 2).add
    (((h1.add ((Function.HasTemperateGrowth.const (2*z.re)).mul h0)).sub
      ((Function.HasTemperateGrowth.const (z.re^2)).mul h2)).pow 2 |>.mul
        (Function.HasTemperateGrowth.const ((2*z.im^2)⁻¹))) |>.add
    (((Function.HasTemperateGrowth.const (z.im^2)).mul (h2.pow 2)).mul
      (Function.HasTemperateGrowth.const (2:ℝ)⁻¹))

/-- The literal real Gaussian in the original matrix coordinates. -/
def realGaussian (z τ : ℍ) : 𝓢((Fin 3→ℝ),ℝ) := by
  let c := Classical.choose (TernaryThetaCoercivity.compact_lower (isCompact_singleton (x:=z)))
  have hc := Classical.choose_spec (TernaryThetaCoercivity.compact_lower (isCompact_singleton (x:=z)))
  refine of_temperate_exponent (fun w => -(2*Real.pi*τ.im)*majorant z w)
    ((Function.HasTemperateGrowth.const _).mul (majorant_temperate z))
    (by dsimp [c];exact mul_pos (by positivity) hc.1 : 0<2*Real.pi*τ.im*c) ?_
  intro w
  have h := mul_le_mul_of_nonneg_left (hc.2 z (Set.mem_singleton z) w)
    (show 0≤2*Real.pi*τ.im by positivity)
  dsimp [c]
  nlinarith

lemma realGaussian_apply (z τ : ℍ) (w : Fin 3→ℝ) :
    realGaussian z τ w=Real.exp (-(2*Real.pi*τ.im)*majorant z w) := rfl

lemma phase_temperate (u : ℝ) :
    (fun w : Fin 3→ℝ => Complex.exp (((2*Real.pi*u*TernaryTraceZero.quadratic w:ℝ):ℂ)*Complex.I)).HasTemperateGrowth := by
  have h0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 0).hasTemperateGrowth
  have h1 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 1).hasTemperateGrowth
  have h2 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).hasTemperateGrowth
  apply Complex.hasTemperateGrowth_exp_mul_I.comp
  exact (Function.HasTemperateGrowth.const (2*Real.pi*u)).mul ((h0.pow 2).add (h1.mul h2))

/-- Actual complex majorized indefinite Gaussian as a Schwartz function. -/
def gaussian (z τ : ℍ) : 𝓢((Fin 3→ℝ),ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun w => Complex.exp (((2*Real.pi*τ.re*TernaryTraceZero.quadratic w:ℝ):ℂ)*Complex.I))
    ((realGaussian z τ).postcompCLM Complex.ofRealCLM)

lemma gaussian_apply (z τ : ℍ) (w : Fin 3→ℝ) : gaussian z τ w=scalarTerm z τ.re τ.im w := by
  rw [gaussian,SchwartzMap.smulLeftCLM_apply_apply (phase_temperate τ.re),
    SchwartzMap.postcompCLM_apply,realGaussian_apply]
  simp only [Complex.ofRealCLM_apply,smul_eq_mul,Complex.ofReal_exp,scalarTerm,uFactor,vFactor,←Complex.exp_add]
  congr 1
  push_cast
  ring

end DirichletWeylBound.TernaryThetaSchwartz
