module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicNumerology
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalHalflineNumerology
open Real

/-- Exact principal conductor cancellation on the line one-half plus a. -/
lemma conductor_cancellation {q C M : ℝ} (hq : 0<q) (hC : 0<C) (hM : 0<M)
    (Δ T U V a ε : ℝ) :
    (Δ*T/(q*sqrt C*sqrt M))*((M*C/q)^(1/2+a)*q^(1/2-a+ε)*U^(1+ε)/V)=
      Δ*T*(M*C/q)^a*q^(-1-a+ε)*(U^(1+ε)/V) := by
  have he : q^(1/2-a+ε)=q^(3/2+ε)*q^(-1-a) := by
    rw [←Real.rpow_add hq];congr 1;ring
  rw [he]
  calc
    _ = ((Δ*T/(q*sqrt C*sqrt M))*((M*C/q)^(1/2+a)*q^(3/2+ε)*U^(1+ε)/V))*q^(-1-a) := by ring
    _ = (Δ*T*(M*C/q)^a*q^ε*(U^(1+ε)/V))*q^(-1-a) := by
      rw [AnisotropicNumerology.conductor_cancellation hq hC hM]
    _ = _ := by
      rw [show -1-a+ε=ε+(-1-a) by ring,Real.rpow_add hq];ring

/-- The stationary three-frequency product is exactly the primal square-root volume. -/
lemma frequency_product (N : Fin 3→ℝ) (hN : ∀i,0<N i) :
    (∏i,sqrt (∏j,N j)/N i)=sqrt (∏j,N j) := by
  have hp : 0<∏j,N j := Finset.prod_pos (fun j _=>hN j)
  have hs := Real.sq_sqrt hp.le
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (div_eq_iff hp.ne').mpr
  rw [pow_succ,hs]
  ring

/-- Both original H sign multipliers have norm one. -/
lemma norm_multiplier {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) :
    ‖AdmissibleShortHArithmetic.multiplier χ b‖=1 := by
  have h := congrArg norm (AdmissibleShortHArithmetic.multiplier_sq χ b)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (AdmissibleShortHArithmetic.multiplier χ b)]

/-- The profile normalization keeps the physical reciprocal q*C² exactly. -/
lemma norm_normalization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (x : ProductMellin.Space 4) (hx : 0<x 3) :
    ‖AdmissibleShortHProfile.normalization χ b x‖=1/((q:ℝ)*((q:ℝ)*x 3)^2) := by
  rw [AdmissibleShortHProfile.normalization,norm_div,norm_multiplier,norm_mul,norm_pow,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

/-- Raw Gaussian X^-3/2 decay and the actual reciprocal-square-modulus normalization
produce the literal Annals prefactor. -/
lemma gaussian_normalization {q C S : ℝ} (hq : 0<q) (hC : 0<C) (hS : 0<S) (Δ T : ℝ) :
    (Δ*T*S*(S/C)^(-(3/2:ℝ)))/(q*C^2)=Δ*T/(q*sqrt C*sqrt S) := by
  have hSC : 0<S/C := div_pos hS hC
  have hp : (S/C)^(-(3/2:ℝ))=C*sqrt C/(S*sqrt S) := by
    rw [Real.rpow_neg hSC.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hSC,
      Real.rpow_one,←Real.sqrt_eq_rpow,Real.sqrt_div hS.le]
    field_simp
  rw [hp]
  have hsC : sqrt C≠0 := (Real.sqrt_pos.mpr hC).ne'
  have hsS : sqrt S≠0 := (Real.sqrt_pos.mpr hS).ne'
  have hc2 : (sqrt C)^2=C := Real.sq_sqrt hC.le
  field_simp
  rw [hc2]

/-- The literal harmonic coefficient and actual H normalization convert the raw stationary
Gaussian prefactor to the precise transverse mass normalization used by the family consumer. -/
lemma actual_gaussian_normalization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (v : DyadicTailSummation.Index) (x : ProductMellin.Space 4) (hx : 0<x 3)
    (N : Fin 3→ℝ) (hN : ∀i,0<N i) (Δ T : ℝ) :
    ‖AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortHProfile.normalization χ b x‖*
      (Δ*T*sqrt (∏i,N i)*(sqrt (∏i,N i)/((q:ℝ)*x 3))^(-(3/2:ℝ)))=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*
        (Δ*T/((q:ℝ)*sqrt ((q:ℝ)*x 3)*sqrt (∏i,sqrt (∏j,N j)/N i))) := by
  rw [norm_mul,norm_normalization χ b x hx,frequency_product N hN]
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : 0<(q:ℝ)*x 3 := mul_pos hq hx
  have hs : 0<sqrt (∏i,N i) := Real.sqrt_pos.mpr (Finset.prod_pos (fun i _=>hN i))
  have h := gaussian_normalization hq hc hs Δ T
  calc
    _ = ‖AdmissibleShortHFullFamily.coefficient q v‖*
        ((Δ*T*sqrt (∏i,N i)*(sqrt (∏i,N i)/((q:ℝ)*x 3))^(-(3/2:ℝ)))/((q:ℝ)*((q:ℝ)*x 3)^2)) := by ring
    _ = _ := by rw [h]

end DirichletWeylBound.PrincipalHalflineNumerology
