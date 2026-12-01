module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Unfold
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Fourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Hecke2

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X11: the key identity `Ξ(projectU θ*F, v) = Λ_q(F) · coef_{residueIndex}(v)` (BLUEPRINT-POS-R7.md §3.1, §3.5)
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **X0 (coef_residue).**  The ported coefficient `TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (affineLift B k b) v`
is `uCoeff 1 (θ*F_{residueIndex}) v` for `F` the Gauss twist (`shintani_eq_component`, `TernaryThetaAffineEvenLift.actual = lift`
for the twist; check `TernaryThetaFrequency.frequency (q*q) 0 1 = 1`). -/
theorem coef_residue (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (b : Bool) (v : ℝ) (hv : 0 < v) :
    TernaryThetaKernelCoefficient.coefficient (q * q) 0 1 (POS.affineLift B k b) v hv =
      uCoeff 1 (POS.shintaniVec b (twistFun B k) (TernaryThetaAffineIndex.residueIndex (q * q))) v := by
  have hlift : POS.affineLift B k b =
      POS.shintaniVec b (twistFun B k) (TernaryThetaAffineIndex.residueIndex (q * q)) := by
    funext τ
    rw [← POS.shintani_eq_component χ b (twistFun B k) τ]
    cases b
    · rw [POS.shintani_even]; rfl
    · rw [POS.shintani_odd]; rfl
  have hfreq : TernaryThetaFrequency.frequency (q * q) 0 1 = 1 := by
    simp [TernaryThetaFrequency.frequency, TernaryThetaCosetArithmetic.representative,
      TernaryTraceZero.quadratic, TernaryThetaCosetKernel.realParameter, TernaryThetaDual.parameter]
  rw [hlift]
  unfold TernaryThetaKernelCoefficient.coefficient uCoeff
  rw [hfreq]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hh : TernaryThetaKernelCoefficient.horizontal v hv x =
      UpperHalfPlane.ofComplex (⟨x, v⟩ : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]; rfl
  rw [hh]

/-- The integrand of `J b v H`. -/
def Jint (b : Bool) (v : ℝ) (H : ℍ → ℂ) (z : ℍ) : ℂ :=
  star (H z) * jWeight b z * ((Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2) : ℝ) : ℂ)

/-- **Integrability leaf (X11a).**  For a regular test function `F` and a rational translate `t`, the integrand of `J b v`
for `F(· + t)` is integrable over `ℍ` (hyperbolic measure).  Proof sketch: in coordinates `r = x/y`, `y` (`dμ = dr dy / y`),
`F(t + (r+i)y)` with `t = a/c` is bounded by `A e^{-b'/(c² y (1+r²))}` for small `y` (cusp decay at `σ∞ = t`,
`Im σ⁻¹ w = 1/(c² y (1+r²))`), by `A e^{-b' y}` for large `y`, and by a constant in between (`F` bounded); the Gaussian
`e^{-4πv r²}` absorbs the `log(1+r²)` growth, and `|jWeight| = 2|r|`. -/
theorem Jint_integrable {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (b : Bool) (v : ℝ) (hv : 0 < v) (t : ℚ) :
    Integrable (Jint b v (transl (t : ℝ) F)) := by
  let s : ℝ := (t : ℝ)
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, s; 0, 1] (by simp [Matrix.det_fin_two])
  have hg : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = (w : ℂ) + s := by
    intro w
    rw [UpperHalfPlane.coe_smul]
    simp [g, UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.σ]
  have hI : Integrable (fun z => star (F z) * gj b v (-s) z) := by
    simpa [s] using integrable_star_mul_gj b hF v (-t) hv
  have hc := (measurePreserving_smul g (volume : Measure ℍ)).integrable_comp_emb
    (measurableEmbedding_const_smul g) |>.mpr hI
  refine hc.congr (Filter.Eventually.of_forall fun w => ?_)
  have hre : (g • w : ℍ).re = w.re + s := by
    have := congrArg Complex.re (hg w); simpa using this
  have him : (g • w : ℍ).im = w.im := by
    have := congrArg Complex.im (hg w); simpa using this
  have hH : UpperHalfPlane.ofComplex ((w : ℂ) + (s : ℝ)) = g • w := by
    rw [← hg]; exact UpperHalfPlane.ofComplex_apply _
  have hH' : UpperHalfPlane.ofComplex ((w : ℂ) + (((t : ℝ)) : ℂ)) = g • w := hH
  have hr : w.re + s + -s = w.re := by ring
  simp only [Function.comp, Jint, transl, hH', hre, him, gj, gjW, jWeight, hr]
  cases b <;> simp [mul_assoc]
  left
  rw [hre, him]
  push_cast
  ring_nf

/-- Pointwise linearity of the integrand of `J` over a finite real-linear combination. -/
theorem Jint_finset_sum {ι : Type*} (s : Finset ι) (b : Bool) (v : ℝ) (c : ι → ℝ) (H : ι → ℍ → ℂ) :
    Jint b v (fun z => ∑ i ∈ s, (c i : ℂ) * H i z) = fun z => ∑ i ∈ s, (c i : ℂ) * Jint b v (H i) z := by
  funext z
  simp only [Jint, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Linearity of `J` over a finite sum of integrable pieces, with real coefficients. -/
theorem J_finset_sum {ι : Type*} (s : Finset ι) (b : Bool) (v : ℝ) (c : ι → ℝ) (H : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Integrable (Jint b v (H i))) :
    J b v (fun z => ∑ i ∈ s, (c i : ℂ) * H i z) = ∑ i ∈ s, (c i : ℂ) * J b v (H i) := by
  have e : J b v (fun z => ∑ i ∈ s, (c i : ℂ) * H i z) = ∫ z, Jint b v (fun z => ∑ i ∈ s, (c i : ℂ) * H i z) z := rfl
  rw [e, Jint_finset_sum, integral_finset_sum _ (fun i hi => (h i hi).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rfl

/-- **X11 (xi_eval).**  The key identity (R7 §3.1):  `Ξ(projectU θ*F, v) = Λ_q(F) · coef_{residueIndex}(v)`,
`Λ_q(F) = A_o + A_e` (`4 ∣ q`), `A_o + (2 − √2 λ₂(F)) A_e` (`q` odd, `λ₂ = B.μ 2 k`).
Proof: X5 gives `Ξ / coef = Jcombo(F)/J(F)`; X7 turns the combination into `(A_o ± A_e) F (+ 2A_e F^{odd})`;
X8 evaluates `J(F^{odd}) = (3/2 − λ₂/√2) J(F)`; linearity of `J` (each translate integrable by cusp decay,
`Jint_integrable`).  `c(v) J(F) ≠ 0` is not needed. -/
theorem xi_eval (hχ : χ.IsPrimitive) (hq : Odd q ∨ 4 ∣ q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hreg : POS.IsRegTest q (twistFun B k)) (b : Bool) (v : ℝ) (hv : 0 < v) :
    Xi (q * q) b (shintaniVecU b (twistFun B k)) v =
      (Lambda q (B.μ 2 k) : ℂ) *
        uCoeff 1 (POS.shintaniVec b (twistFun B k) (TernaryThetaAffineIndex.residueIndex (q * q))) v := by
  obtain ⟨c, -, hc⟩ := unfold_orbits (q := q) b
  obtain ⟨h1, h2⟩ := hc _ hreg v hv
  rw [h2, h1]
  suffices hJ : Jcombo (q * q) b v (twistFun B k) = (Lambda q (B.μ 2 k) : ℂ) * J b v (twistFun B k) by
    rw [hJ]; ring
  obtain ⟨he4, hodd⟩ := translate_combination hχ hq B k
  have hTo : Odd q → J b v (transl (1 / 2) (twistFun B k)) =
      ((Real.sqrt 2 * B.μ 2 k - 2 : ℝ) : ℂ) * J b v (twistFun B k) := fun h =>
    J_translate_half hχ h B k hreg b v hv
  generalize hFdef : twistFun B k = F at hreg he4 hodd hTo ⊢
  have hint : ∀ t : ℚ, Integrable (Jint b v (transl (t : ℝ) F)) := fun t => Jint_integrable hreg b v hv t
  have h0 : Integrable (Jint b v F) := by
    have := hint 0
    have e : transl ((0 : ℚ) : ℝ) F = F := by
      funext z; simp [transl]
    rwa [e] at this
  have hint' : ∀ u d : ℕ, Integrable (Jint b v (transl (-((u : ℝ) / d)) F)) := by
    intro u d
    have := hint (-((u : ℚ) / d))
    push_cast at this
    exact this
  -- Jcombo = J (combo F)
  set P : ℕ → Finset ℕ := fun d => (Finset.range d).filter (fun u => Nat.Coprime u d) with hP
  set w : ℕ → ℝ := fun d => ((wLocal (q * q) d : ℚ) : ℝ) with hw
  have hinner : ∀ d, Integrable (Jint b v (fun z => ∑ u ∈ P d,
      (w d : ℂ) * transl (-((u : ℝ) / d)) F z)) := by
    intro d
    rw [Jint_finset_sum (P d) b v (fun _ => w d)]
    exact integrable_finset_sum _ fun u _ => (hint' u d).const_mul _
  have hcombo : Jcombo (q * q) b v F = J b v (combo (q * q) F) := by
    have e1 : combo (q * q) F = fun z => ∑ d ∈ (4 * (q * q)).divisors, ((1 : ℝ) : ℂ) *
        ∑ u ∈ P d, (w d : ℂ) * transl (-((u : ℝ) / d)) F z := by
      funext z; simp [combo, hP, hw]
    rw [e1, J_finset_sum _ b v (fun _ => 1) _ (fun d _ => hinner d)]
    unfold Jcombo
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [J_finset_sum (P d) b v (fun _ => w d) _ (fun u _ => ?_)]
    · simp [hP, hw]
    · exact hint' u d
  rw [hcombo]
  unfold Lambda
  split_ifs with h4
  · rw [he4 h4]
    have := J_finset_sum (Finset.univ : Finset Unit) b v (fun _ => ((Ao (q * q) + Ae (q * q) : ℚ) : ℝ))
      (fun _ => F) (fun _ _ => h0)
    simpa using this
  · have hq' : Odd q := hq.resolve_right h4
    rw [hodd hq']
    have hT := hTo hq'
    have hT1 : Integrable (Jint b v (transl (1 / 2) F)) := by
      have := hint (1 / 2)
      push_cast at this
      exact this
    have hfun : (fun z => (((Ao (q * q) - Ae (q * q) : ℚ) : ℝ) : ℂ) * F z +
        2 * (((Ae (q * q) : ℚ) : ℝ) : ℂ) * ((F z - transl (1 / 2) F z) / 2)) =
        fun z => ∑ i : Fin 2, ((![((Ao (q * q) : ℚ) : ℝ), -((Ae (q * q) : ℚ) : ℝ)] i : ℝ) : ℂ) *
          (![F, transl (1 / 2) F] i) z := by
      funext z
      simp [Fin.sum_univ_two]
      ring
    rw [hfun, J_finset_sum _ b v _ _ (by
      intro i _; fin_cases i
      · exact h0
      · exact hT1)]
    simp only [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hT]
    push_cast
    ring

/-- **`Λ_q > 0`** (R7 §3.5, proved from X9b and X10): for `4 ∣ q`, `A_o + A_e > 0`; for `q` odd,
`A_o + (2 − √2λ₂)A_e ≥ A_o − A_e > 0` since `√2 λ₂ ≤ 3` and `A_e ≥ 0`. -/
theorem Lambda_pos (hχ : χ.IsPrimitive) (hq : Odd q ∨ 4 ∣ q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    0 < Lambda q (B.μ 2 k) := by
  obtain ⟨hAe, hlt⟩ := Ao_gt_Ae (q * q)
  have hAe' : (0 : ℝ) ≤ ((Ae (q * q) : ℚ) : ℝ) := by exact_mod_cast hAe
  have hlt' : ((Ae (q * q) : ℚ) : ℝ) < ((Ao (q * q) : ℚ) : ℝ) := by exact_mod_cast hlt
  unfold Lambda
  split_ifs with h4
  · push_cast; linarith
  · have hodd : Odd q := by
      rcases hq with h | h
      · exact h
      · exact absurd h h4
    have h2 := lam2_le hχ hodd B k hρ
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    have h3 : Real.sqrt 2 * B.μ 2 k ≤ 3 := by
      have := mul_le_mul_of_nonneg_left h2 hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    nlinarith

end DirichletWeylBound.POS.Unit.Xi
