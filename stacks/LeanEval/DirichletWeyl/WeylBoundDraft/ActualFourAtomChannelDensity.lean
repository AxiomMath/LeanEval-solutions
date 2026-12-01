module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourAtomChannelData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualFourAtomChannelDensity
open Complex CubicAFEIndex FourBoundaryAtomFamily BoundaryChannelDensityNormalization
variable {m : ℕ} [NeZero m]

/-- The genuine original-q counting weight, before any grouped-row normalization. -/
def weight (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (C : ℂ) : ℝ :=
  ((Nat.totient (4*m):ℝ)/mass h χ ψ a)/(2*Real.pi)*‖C‖^2

theorem weight_nonneg (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (C : ℂ) : 0≤weight h χ ψ a C := by
  unfold weight
  exact mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) (positive h χ ψ a).le)
    (by positivity)) (sq_nonneg _)

theorem weight_cast (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (C : ℂ) :
    ((Nat.totient (4*m):ℂ)/(mass h χ ψ a:ℂ))/(2*Real.pi:ℂ)*((‖C‖^2:ℝ):ℂ)=
      (weight h χ ψ a C:ℂ) := by
  simp only [weight,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_ofNat]

/-- Exact original-q LOW evaluation with the actual lifted inducing data. -/
theorem low_sum (h : (4:ℕ).Coprime m) (χ ψ μ ν : DirichletCharacter ℂ (4*m))
    (hχ : χ.IsPrimitive) (hp : μ*ν=χ^2) (hl : μ.conductor*ν.conductor∣4*m) (hμ : μ.Even)
    (a : Index h χ ψ) (C : ℂ) (T t : ℝ)
    (hf : ∀ n hn,AllCuspEvenAtomGram.factor χ ψ (value h χ ψ a) t n hn=
      C*EisensteinHecke.coefficient (4*m) (χ*μ⁻¹) t n) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T p t)=if 0<t then
      (weight h χ ψ a C:ℂ)*SpectralTest.lowTest T (t:ℂ)*
        ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have hq : 4*m≠1 := by have := NeZero.pos m;omega
  have H := sum_of_factor χ ψ μ ν hχ hp hl hq hμ (value h χ ψ a) (mass h χ ψ a) C _
    (AFEWeightedLowPacket.packet T χ) t hf
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  simpa only [weight_cast,AllCuspAFEAtomDensity.lowTerm] using H

/-- Every genuine four-tensor atom has summable original LOW terms and
nonnegative real density for the primitive original character. No nonquadratic premise. -/
theorem low (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (T t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T p t) ∧
      (χ.IsPrimitive→0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T p t).re) := by
  obtain ⟨μ,ν,hp,hl,hμ,C,hC⟩ := FourAtomChannelData.data h χ ψ a.2
  have hf : ∀ n hn,AllCuspEvenAtomGram.factor χ ψ (value h χ ψ a) t n hn=
      C a.1 t*EisensteinHecke.coefficient (4*m) (χ*μ⁻¹) t n := hC a.1 t
  refine ⟨?_,?_⟩
  · exact summable_of_factor χ ψ μ hμ (value h χ ψ a) (mass h χ ψ a) (C a.1 t) _
      (AFEWeightedLowPacket.packet T χ) t hf
      (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  · intro hχ
    rw [low_sum h χ ψ μ ν hχ hp hl hμ a (C a.1 t) T t hf]
    split_ifs
    · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      exact mul_nonneg (mul_nonneg (weight_nonneg h χ ψ a _) (SpectralTest.lowTest_real_nonneg T t)) (by positivity)
    · simp

/-- Exact original-q SHORT evaluation with the actual lifted inducing data. -/
theorem short_sum (h : (4:ℕ).Coprime m) (χ ψ μ ν : DirichletCharacter ℂ (4*m))
    (hχ : χ.IsPrimitive) (hp : μ*ν=χ^2) (hl : μ.conductor*ν.conductor∣4*m) (hμ : μ.Even)
    (a : Index h χ ψ) (C : ℂ) (T Δ t : ℝ)
    (hf : ∀ n hn,AllCuspEvenAtomGram.factor χ ψ (value h χ ψ a) t n hn=
      C*EisensteinHecke.coefficient (4*m) (χ*μ⁻¹) t n) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T Δ p t)=if 0<t then
      (weight h χ ψ a C:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
        ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  have hq : 4*m≠1 := by have := NeZero.pos m;omega
  have H := sum_of_factor χ ψ μ ν hχ hp hl hq hμ (value h χ ψ a) (mass h χ ψ a) C _
    (AFEWeightedShortPacket.packet T Δ χ) t hf
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  simpa only [weight_cast,AllCuspAFEAtomDensity.shortTerm] using H

/-- Every genuine four-tensor atom has summable original SHORT terms and
nonnegative real density for the primitive original character. No nonquadratic premise. -/
theorem short (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (T Δ t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T Δ p t) ∧
      (χ.IsPrimitive→0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ (value h χ ψ a) (mass h χ ψ a) T Δ p t).re) := by
  obtain ⟨μ,ν,hp,hl,hμ,C,hC⟩ := FourAtomChannelData.data h χ ψ a.2
  have hf : ∀ n hn,AllCuspEvenAtomGram.factor χ ψ (value h χ ψ a) t n hn=
      C a.1 t*EisensteinHecke.coefficient (4*m) (χ*μ⁻¹) t n := hC a.1 t
  refine ⟨?_,?_⟩
  · exact summable_of_factor χ ψ μ hμ (value h χ ψ a) (mass h χ ψ a) (C a.1 t) _
      (AFEWeightedShortPacket.packet T Δ χ) t hf
      (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  · intro hχ
    rw [short_sum h χ ψ μ ν hχ hp hl hμ a (C a.1 t) T Δ t hf]
    split_ifs
    · simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      exact mul_nonneg (mul_nonneg (weight_nonneg h χ ψ a _) ((AdmissibleShortTest.real_pos T Δ t).le)) (by positivity)
    · simp

end DirichletWeylBound.ActualFourAtomChannelDensity
