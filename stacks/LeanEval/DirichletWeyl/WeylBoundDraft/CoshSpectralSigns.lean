module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate
namespace DirichletWeylBound.CoshSpectralSigns
open CoshSpectralOperator CoshSpectralSeries CoshLocalizedBounds

def conjugate (H : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap H

lemma conjugate_apply (H : SchwartzMap ℝ ℂ) (u : ℝ) : conjugate H u=conj (H u) := rfl

lemma derivative_conjugate (k : ℕ) (H : SchwartzMap ℝ ℂ) (u : ℝ) :
    derivative k (conjugate H) u=conj (derivative k H u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have h1 : derivative (k+1) (conjugate H)=SchwartzMap.derivCLM ℂ ℂ (derivative k (conjugate H)) :=
      Function.iterate_succ_apply' _ _ _
    have h2 : derivative (k+1) H=SchwartzMap.derivCLM ℂ ℂ (derivative k H) :=
      Function.iterate_succ_apply' _ _ _
    rw [h1,h2,SchwartzMap.derivCLM_apply,SchwartzMap.derivCLM_apply]
    have he : (derivative k (conjugate H) : ℝ → ℂ)=fun v => conj (derivative k H v) := funext ih
    rw [he]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
      ((derivative k H).hasDerivAt u)).deriv

lemma coefficient_conj (x : ℝ) (j : ℕ) : conj (coefficient 1 x j)=coefficient (-1) x j := by
  simp [coefficient,map_ofNat]

lemma expansion_conjugate (N : ℕ) (x : ℝ) (H : SchwartzMap ℝ ℂ) (u : ℝ) :
    conj (expansion N 1 x (conjugate H) u)=expansion N (-1) x H u := by
  simp only [expansion,sum_apply,smul_apply,smul_eq_mul,map_sum,map_mul,
    derivative_conjugate,Complex.conj_conj,coefficient_conj]

lemma derivativeMass_conjugate (H : SchwartzMap ℝ ℂ) (k : ℕ) :
    derivativeMass (conjugate H) k=derivativeMass H k := by
  unfold derivativeMass
  change (∫ u : ℝ, ‖iteratedFDeriv ℝ k (Complex.conjLIE ∘ H) u‖)=_
  simp_rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]

lemma integral_conjugate (H : SchwartzMap ℝ ℂ) (x : ℝ) :
    conj (∫ u : ℝ, conjugate H u*Complex.exp (I*x*u^2/2))=
      ∫ u : ℝ, H u*Complex.exp (I*(-x)*u^2/2) := by
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [map_mul,conjugate_apply,Complex.conj_conj,← Complex.exp_conj,map_div₀,
    map_ofNat,map_pow,Complex.conj_I,Complex.conj_ofReal]
  congr 2
  ring

def prefactor (s x : ℝ) : ℂ := (Real.sqrt (2*Real.pi/x) : ℂ)*Complex.exp (I*s*Real.pi/4)

lemma prefactor_one (x : ℝ) : prefactor 1 x=(Real.sqrt (2*Real.pi/x) : ℂ)*Complex.exp (I*Real.pi/4) := by
  simp [prefactor]

lemma prefactor_conj (x : ℝ) : conj (prefactor 1 x)=prefactor (-1) x := by
  simp [prefactor,← Complex.exp_conj,map_ofNat]

lemma norm_prefactor (s x : ℝ) : ‖prefactor s x‖=Real.sqrt (2*Real.pi/x) := by
  have he : I*(s : ℂ)*Real.pi/4=I*((s*Real.pi/4 : ℝ) : ℂ) := by push_cast;ring
  rw [prefactor,norm_mul,he,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Both stationary signs retain their exact finite even-derivative corrections. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (H : SchwartzMap ℝ ℂ) (B : ℝ), 0≤B →
      (∀ i≤2*N+2, derivativeMass H i≤B) → ∀ s x : ℝ, s^2=1 → 0<x →
      ‖(∫ u : ℝ, H u*Complex.exp (I*((s*x : ℝ) : ℂ)*u^2/2))-prefactor s x*expansion N s x H 0‖≤
        C*B*x^(-1/2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := CoshSpectralSeries.exists_bound N
  refine ⟨C,hC,?_⟩
  intro H B hB hb s x hs hx
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa only [prefactor,one_mul,Complex.ofReal_one,mul_one] using hCb H B hB hb x hx
  · have h := hCb (conjugate H) B hB (by intro i hi;rw [derivativeMass_conjugate];exact hb i hi) x hx
    rw [← prefactor_one] at h
    rw [← Complex.norm_conj,map_sub,map_mul,integral_conjugate,prefactor_conj,expansion_conjugate] at h
    simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one] using h

/-- A concrete signed Fourier remainder, not an unnamed big-O term. -/
def signedRemainder (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) : ℂ :=
  if s=1 then dualRemainder N x H else conj (dualRemainder N x (conjugate H))

lemma signed_expansion (N : ℕ) {s x : ℝ} (hs : s^2=1) (hx : 0<x) (H : SchwartzMap ℝ ℂ) :
    (∫ u : ℝ, H u*Complex.exp (I*((s*x : ℝ) : ℂ)*u^2/2))=
      prefactor s x*(expansion N s x H 0+signedRemainder N s x H) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa [prefactor,signedRemainder] using stationary_expansion N hx H
  · have h := congrArg conj (stationary_expansion N hx (conjugate H))
    rw [← prefactor_one] at h
    rw [integral_conjugate,map_mul,map_add,prefactor_conj,expansion_conjugate] at h
    simpa [signedRemainder,show (-1 : ℝ)≠1 by norm_num] using h

end DirichletWeylBound.CoshSpectralSigns
