module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddCoefficient
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRamifiedOddFinite TernaryThetaRamifiedOddBounds TernaryThetaRamifiedOddRegularity
open TernaryThetaKernelCoefficient (horizontal continuous_horizontal coefficient)
open TernaryThetaFrequency (frequency index norm_e continuous_e)
open TernaryThetaCosetTranslation (e)
open TernaryThetaOddSchwartz (negative)
variable {q : ℕ} [NeZero q]

/-- Original-character signed Gaussian on the original level-q² integer point. -/
def gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fin 3→ℤ) (z : ℍ) : ℂ :=
  χ (w 0:ZMod q)*(negative z (TernaryThetaCosetKernel.point (q*q) 0 w):ℂ)*
    (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (TernaryThetaCosetKernel.point (q*q) 0 w)):ℂ)

def fiberSum (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) : ℂ :=
  ∑'w : Fin 3→ℤ,if index (q*q) 0 w=n then gaussian χ v w z else 0

lemma gaussian_term (χ : DirichletCharacter ℂ q) (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) (z : ℍ) :
    gaussian χ v w z=indexedTerm χ z (horizontal v hv 0) w := by
  rw [indexed_formula]
  unfold TernaryThetaCosetKernel.term
  rw [TernaryThetaFrequency.scalar_factor]
  simp [horizontal,gaussian,e,mul_assoc]

lemma continuous_gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) :
    Continuous (gaussian χ v w) := by
  change Continuous (fun z=>gaussian χ v w z)
  simp_rw [gaussian_term χ v hv]
  have hp : Continuous (fun z : ℍ=>(z,horizontal v hv 0)) := continuous_id.prodMk continuous_const
  have h := (continuous_indexed χ w).comp hp
  exact h

lemma continuous_summand (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0<v)
    (w : Fin 3→ℤ) :
    Continuous (fun x=>e (-frequency (q*q) 0 n*x)*indexedTerm χ z (horizontal v hv x) w) := by
  have hp : Continuous (fun x : ℝ=>(z,horizontal v hv x)) := continuous_const.prodMk (continuous_horizontal v hv)
  have ht := (continuous_indexed χ w).comp hp
  exact (continuous_e.comp (continuous_const.mul continuous_id)).mul ht

lemma summand_norm (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0<v)
    (w : Fin 3→ℤ) (x : ℝ) :
    ‖e (-frequency (q*q) 0 n*x)*indexedTerm χ z (horizontal v hv x) w‖=
      ‖indexedTerm χ z (horizontal v hv 0) w‖ := by
  rw [norm_mul,norm_e,one_mul]
  simp only [indexed_formula,norm_mul,TernaryThetaCosetKernel.norm_term]
  rfl

lemma summand_coefficient (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0<v)
    (w : Fin 3→ℤ) :
    (∫x in Ioc (0:ℝ) 1,e (-frequency (q*q) 0 n*x)*indexedTerm χ z (horizontal v hv x) w)=
      if index (q*q) 0 w=n then gaussian χ v w z else 0 := by
  simp_rw [indexed_formula]
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have he : (fun x=>e (-frequency (q*q) 0 n*x)*(χ (w 0:ZMod q)*
      ((negative z (TernaryThetaCosetKernel.point (q*q) 0 w):ℂ)*
        TernaryThetaCosetKernel.term (q*q) 0 z (horizontal v hv x) w)))=
      fun x=>(χ (w 0:ZMod q)*(negative z (TernaryThetaCosetKernel.point (q*q) 0 w):ℂ))*
        (e (-frequency (q*q) 0 n*x)*TernaryThetaCosetKernel.term (q*q) 0 z (horizontal v hv x) w) := by
    funext x
    ring
  rw [he,intervalIntegral.integral_const_mul]
  change _*(∫x : ℝ in 0..1,e (-frequency (q*q) 0 n*x)*
    TernaryThetaPartialDerivatives.scalarTerm z x v (TernaryThetaCosetKernel.point (q*q) 0 w))=_
  rw [TernaryThetaFrequency.summand_coefficient]
  split_ifs <;> simp [gaussian]

lemma raw_coefficient (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 n (raw χ z) v hv=fiberSum χ n z v := by
  have hs := (summable_indexed χ z (horizontal v hv 0)).norm
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (F:=fun w x=>e (-frequency (q*q) 0 n*x)*indexedTerm χ z (horizontal v hv x) w)
    (f:=fun x=>e (-frequency (q*q) 0 n*x)*raw χ z (horizontal v hv x))
    (fun w _=>‖indexedTerm χ z (horizontal v hv 0) w‖)
    (fun w=>(continuous_summand χ n z v hv w).aestronglyMeasurable)
    (fun w=>ae_of_all _ (fun x=>(summand_norm χ n z v hv w x).le))
    (ae_of_all _ (fun _=>hs)) (integrableOn_const (by simp))
    (ae_of_all _ (fun x=>by rw [raw_eq];exact (summable_indexed χ z (horizontal v hv x)).hasSum.mul_left _))
  exact h.tsum_eq.symm.trans (tsum_congr (summand_coefficient χ n z v hv))

lemma normalized_coefficient (χ : DirichletCharacter ℂ q) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 n (normalized χ z) v hv=((v^(3/2:ℝ):ℝ):ℂ)*fiberSum χ n z v := by
  unfold coefficient normalized
  change (∫x in Ioc (0:ℝ) 1,e (-frequency (q*q) 0 n*x)*(((v^(3/2:ℝ):ℝ):ℂ)*raw χ z (horizontal v hv x)))=_
  simp_rw [mul_left_comm (e _) ((v^(3/2:ℝ):ℝ):ℂ)]
  rw [integral_const_mul]
  congr 1
  exact raw_coefficient χ n z v hv

end DirichletWeylBound.TernaryThetaRamifiedOddCoefficient
