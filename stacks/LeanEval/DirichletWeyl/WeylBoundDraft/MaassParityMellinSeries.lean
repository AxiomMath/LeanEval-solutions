module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassFourierMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MaassParityMellinSeries
open Complex MeasureTheory Set

/-- The positive series corresponding to an even signed Fourier expansion. -/
def evenSeries (ν ρ : ℂ) (A : ℕ → ℂ) (y : ℝ) : ℂ :=
  (2*ρ)*MaassFourierMellin.fourier ν (2*Real.pi) A y

/-- The genuine y-weighted horizontal derivative series of an odd signed expansion. -/
def oddSeries (ν ρ : ℂ) (A : ℕ → ℂ) (y : ℝ) : ℂ :=
  (4*(Real.pi:ℂ)*I*ρ)*(y:ℂ)*MaassFourierMellin.fourier ν (2*Real.pi) (fun n => (n:ℂ)*A n) y

/-- Exact simplification of the K Mellin constant at the actual frequency 2π. -/
lemma frequency_constant (s : ℂ) :
    (2:ℂ)^(s-2)*((2*Real.pi:ℝ):ℂ)^(-s)=(1/4:ℂ)*(Real.pi:ℂ)^(-s) := by
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le]
  have hp : (2:ℂ)^(s-2)*(2:ℂ)^(-s)=(1/4:ℂ) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    norm_num [show s-2+-s=(-2:ℂ) by ring,Complex.cpow_neg]
  norm_num only [Complex.ofReal_ofNat]
  rw [← mul_assoc,hp]

/-- Multiplication by n corresponds exactly to shifting the L-series argument. -/
lemma LSeries_shift (A : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => (n:ℂ)*A n) (s+1)=LSeries A s := by
  rw [MaassFourierMellin.LSeries_eq_positive,MaassFourierMellin.LSeries_eq_positive]
  apply tsum_congr
  intro n
  have hn : (n.val:ℂ)≠0 := by exact_mod_cast n.pos.ne'
  rw [Complex.cpow_add _ _ hn,Complex.cpow_one]
  field_simp

lemma multiplied_bound {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0<n → ‖A n‖ ≤ C*(n:ℝ)^k) :
    ∀ n : ℕ, 0<n → ‖(n:ℂ)*A n‖ ≤ C*(n:ℝ)^(k+1) := by
  intro n hn
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)*(C*(n:ℝ)^k) := mul_le_mul_of_nonneg_left (hA n hn) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Rigorous termwise Mellin integrability for the actual even series. -/
theorem even_integrable {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0<n → ‖A n‖ ≤ C*(n:ℝ)^k)
    {ν s : ℂ} (hν : |ν.re|<s.re) (hs : (k:ℝ)+1<s.re) (ρ : ℂ) :
    IntegrableOn (fun y : ℝ => evenSeries ν ρ A y*(y:ℂ)^(s-3/2)) (Ioi 0) := by
  change Integrable _ (volume.restrict (Ioi 0))
  simpa only [evenSeries,mul_assoc] using
    (MaassFourierMellin.integrable hA hν hs (by positivity : 0<2*Real.pi)).const_mul (2*ρ)

/-- The 2π convention gives exactly rho1/2 in the even Mellin transform. -/
theorem even_integral {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0<n → ‖A n‖ ≤ C*(n:ℝ)^k)
    {ν s : ℂ} (hν : |ν.re|<s.re) (hs : (k:ℝ)+1<s.re) (ρ : ℂ) :
    (∫ y : ℝ in Ioi 0, evenSeries ν ρ A y*(y:ℂ)^(s-3/2))=
      (ρ/2)*(Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*LSeries A s := by
  have heq : (∫ y : ℝ in Ioi 0, evenSeries ν ρ A y*(y:ℂ)^(s-3/2)) =
      (2*ρ)*(∫ y : ℝ in Ioi 0, MaassFourierMellin.fourier ν (2*Real.pi) A y*(y:ℂ)^(s-3/2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    unfold evenSeries
    ring
  rw [heq,MaassFourierMellin.integral hA hν hs (by positivity : 0<2*Real.pi)]
  have hp := frequency_constant s
  linear_combination 2*ρ*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*LSeries A s*hp

lemma odd_kernel (ν ρ : ℂ) (A : ℕ → ℂ) (s : ℂ) {y : ℝ} (hy : 0<y) :
    oddSeries ν ρ A y*(y:ℂ)^(s-3/2)=
      (4*(Real.pi:ℂ)*I*ρ)*(MaassFourierMellin.fourier ν (2*Real.pi) (fun n => (n:ℂ)*A n) y *
        (y:ℂ)^((s+1)-3/2)) := by
  have hp : (y:ℂ)*(y:ℂ)^(s-3/2)=(y:ℂ)^((s+1)-3/2) := by
    nth_rw 1 [← Complex.cpow_one (y:ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
    congr 1
    ring
  unfold oddSeries
  linear_combination (4*(Real.pi:ℂ)*I*ρ)*MaassFourierMellin.fourier ν (2*Real.pi) (fun n => (n:ℂ)*A n) y*hp

/-- The exact y*Dx series has an absolutely convergent Mellin integral in the same coefficient half-plane. -/
theorem odd_integrable {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0<n → ‖A n‖ ≤ C*(n:ℝ)^k)
    {ν s : ℂ} (hν : |ν.re|<(s+1).re) (hs : (k:ℝ)+1<s.re) (ρ : ℂ) :
    IntegrableOn (fun y : ℝ => oddSeries ν ρ A y*(y:ℂ)^(s-3/2)) (Ioi 0) := by
  have hb : ((k+1:ℕ):ℝ)+1<(s+1).re := by norm_num only [Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.one_re]; linarith
  have hh : IntegrableOn (fun y : ℝ => (4*(Real.pi:ℂ)*I*ρ)*
      (MaassFourierMellin.fourier ν (2*Real.pi) (fun n => (n:ℂ)*A n) y*(y:ℂ)^((s+1)-3/2))) (Ioi 0) :=
    (MaassFourierMellin.integrable (multiplied_bound hA) hν hb
      (by positivity : 0<2*Real.pi)).const_mul (4*(Real.pi:ℂ)*I*ρ)
  apply IntegrableOn.congr_fun hh _ measurableSet_Ioi
  intro y hy
  exact (odd_kernel ν ρ A s hy).symm

/-- The odd horizontal derivative gives exactly I*rho1 and both shifted Gamma arguments. -/
theorem odd_integral {A : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (hA : ∀ n : ℕ, 0<n → ‖A n‖ ≤ C*(n:ℝ)^k)
    {ν s : ℂ} (hν : |ν.re|<(s+1).re) (hs : (k:ℝ)+1<s.re) (ρ : ℂ) :
    (∫ y : ℝ in Ioi 0, oddSeries ν ρ A y*(y:ℂ)^(s-3/2))=
      (I*ρ)*(Real.pi:ℂ)^(-s)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*LSeries A s := by
  have hb : ((k+1:ℕ):ℝ)+1<(s+1).re := by norm_num only [Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.one_re]; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => odd_kernel ν ρ A s hy),
    integral_const_mul,MaassFourierMellin.integral (multiplied_bound hA) hν hb (by positivity : 0<2*Real.pi),LSeries_shift]
  have hp := frequency_constant (s+1)
  have hπ : (Real.pi:ℂ)*(Real.pi:ℂ)^(-(s+1))=(Real.pi:ℂ)^(-s) := by
    nth_rw 1 [← Complex.cpow_one (Real.pi:ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    congr 1
    ring
  calc
    _ = (4*(Real.pi:ℂ)*I*ρ)*((1/4:ℂ)*(Real.pi:ℂ)^(-(s+1)))*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*LSeries A s := by
      linear_combination (4*(Real.pi:ℂ)*I*ρ)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*LSeries A s*hp
    _ = _ := by linear_combination I*ρ*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*LSeries A s*hπ

end DirichletWeylBound.MaassParityMellinSeries
