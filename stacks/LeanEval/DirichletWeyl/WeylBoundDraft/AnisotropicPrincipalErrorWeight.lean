module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicCoordinateEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalErrorWeight
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicPrincipalRectangle AnisotropicCoordinateEnvelope
attribute [local instance] Classical.propDecidable

/-- Exact amplitude weight on a horizontal side of a genuine moving-coordinate rectangle. -/
def boundaryWeight (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ)
    (j : Fin 4) (u : Fin 3 → ℝ) (r x y : ℝ) : ℝ :=
  AnisotropicPrincipalEnvelope.weight L F
    (Function.update (fixed σ j u) j ((x:ℂ)+(r:ℂ)*I)) y

theorem exists_horizontal_bound (a ε : ℝ) (ha : 1/2<a) (ha1 : a≤1) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (σ : Fin 4 → ℝ) (j : Fin 4) (u : Fin 3 → ℝ) (R r x y : ℝ),
      (∀i,i≠j → a≤σ i) → good u R → |r|≤R → a≤x → R < |y| →
      ‖coordinate χ L F (fixed σ j u) j y ((x:ℂ)+(r:ℂ)*I)‖≤
        C*(q:ℝ)^(1-a+ε)/( |y|-R)^4*boundaryWeight L F σ j u r x y := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalEnvelope.exists_coordinate_bound a ε ha ha1 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F σ j u R r x y hσ hu hr hx hy
  apply hb q hq χ hχ L hL F _ j _ R y ?_ ?_ hy
  · intro i
    by_cases hij : i=j
    · subst i;simpa using hx
    · simpa only [Function.update_of_ne hij,fixed_re] using hσ i hij
  · intro i
    by_cases hij : i=j
    · subst i;simpa using hr
    · simpa only [Function.update_of_ne hij] using fixed_im hu i hij

/-- The complete amplitude-only error majorant. The finite-box branch contains actual vertical
tails and both horizontal edge envelopes. The complement retains full transverse mass. -/
def majorant (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ)
    (j : Fin 4) (u : Fin 3 → ℝ) (c R y Hminus Hplus : ℝ) : ℝ :=
  if good u R then (Hminus+Hplus)*(2*c)/( |y|-R)^4+
    ((∫t in (Icc (-R) R)ᶜ,verticalWeight L F σ j u (1+c) y t)+
      (∫t in (Icc (-R) R)ᶜ,verticalWeight L F σ j u (1-c) y t))/c^4
  else ((∫t : ℝ,verticalWeight L F σ j u (1+c) y t)+
      (∫t : ℝ,verticalWeight L F σ j u (1-c) y t))/c^4

lemma majorant_nonneg (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude) (σ : Fin 4 → ℝ)
    (j : Fin 4) (u : Fin 3 → ℝ) (c R y Hminus Hplus : ℝ) (hc : 0≤c)
    (hm : 0≤Hminus) (hp : 0≤Hplus) : 0≤majorant L F σ j u c R y Hminus Hplus := by
  have hw (a t : ℝ) : 0≤verticalWeight L F σ j u a y t :=
    AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _
  have hta : 0≤∫t in (Icc (-R) R)ᶜ,verticalWeight L F σ j u (1-c) y t := integral_nonneg (hw (1-c))
  have htb : 0≤∫t in (Icc (-R) R)ᶜ,verticalWeight L F σ j u (1+c) y t := integral_nonneg (hw (1+c))
  have hfa : 0≤∫t : ℝ,verticalWeight L F σ j u (1-c) y t := integral_nonneg (hw (1-c))
  have hfb : 0≤∫t : ℝ,verticalWeight L F σ j u (1+c) y t := integral_nonneg (hw (1+c))
  unfold majorant
  split_ifs <;> positivity

/-- Uniform conductor-sensitive control of each literal principal contour error from F alone.
No bound on the principal residual, error integral, or Fourier transform is a premise. -/
theorem exists_error_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (σ : Fin 4 → ℝ),(∀i,σ i=1-c ∨ σ i=1+c) →
      ∀(j : Fin 4) (u : Fin 3 → ℝ) (R y : ℝ),0≤R → R < |y| →
      Integrable (verticalWeight L F σ j u (1-c) y) → Integrable (verticalWeight L F σ j u (1+c) y) →
      ∀Hminus Hplus : ℝ,
      (good u R → ∀x∈Icc (1-c) (1+c),boundaryWeight L F σ j u (-R) x y≤Hminus) →
      (good u R → ∀x∈Icc (1-c) (1+c),boundaryWeight L F σ j u R x y≤Hplus) →
      ‖error χ L F y σ j (1-c) (1+c) R u‖≤
        C*(q:ℝ)^(c+ε)*majorant L F σ j u c R y Hminus Hplus := by
  obtain ⟨Cv,hCv,hv⟩ := exists_vertical_bound c ε hc hc2 hε
  obtain ⟨Ch,hCh,hh⟩ := exists_horizontal_bound (1-c) ε (by linarith) (by linarith) hε
  let C := Cv+Ch
  have hC : 0<C := by dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F σ hσ j u R y hR hy hwa hwb Hminus Hplus hm hp
  let K := C*(q:ℝ)^(c+ε)
  have hK : 0≤K := by dsimp [K];positivity
  have hCvC : Cv≤C := by dsimp [C];linarith
  have hChC : Ch≤C := by dsimp [C];linarith
  have hmixed (a : ℝ) (ha : a=1-c ∨ a=1+c) (i : Fin 4) :
      Function.update σ j a i=1-c ∨ Function.update σ j a i=1+c := by
    by_cases hij : i=j
    · subst i;simpa using ha
    · simpa only [Function.update_of_ne hij] using hσ i
  have hvertical (a : ℝ) (ha : a=1-c ∨ a=1+c) (t : ℝ) :
      ‖coordinate χ L F (fixed σ j u) j y ((a:ℂ)+(t:ℂ)*I)‖≤K/c^4*verticalWeight L F σ j u a y t := by
    have hw := AnisotropicPrincipalEnvelope.weight_nonneg L hL F
      (verticalLine (Function.update σ j a) (CoordinateIntegral.insert j t u)) y
    exact (hv q hq χ hχ L hL F σ j u a (hmixed a ha) y t).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCvC (by positivity)) (by positivity)) hw)
  have hlower (i : Fin 4) (_hi : i≠j) : 1-c≤σ i := by
    rcases hσ i with hi|hi
    · exact hi.ge
    · rw [hi];linarith
  have he : 1-(1-c)+ε=c+ε := by ring
  have hhorizontal (r x H : ℝ) (hu : good u R) (hr : |r|≤R) (hx : x∈Icc (1-c) (1+c))
      (hw : boundaryWeight L F σ j u r x y≤H) :
      ‖coordinate χ L F (fixed σ j u) j y ((x:ℂ)+(r:ℂ)*I)‖≤K/( |y|-R)^4*H := by
    have hn := AnisotropicPrincipalEnvelope.weight_nonneg L hL F
      (Function.update (fixed σ j u) j ((x:ℂ)+(r:ℂ)*I)) y
    have hb := hh q hq χ hχ L hL F σ j u R r x y hlower hu hr hx.1 hy
    rw [he] at hb
    exact hb.trans (mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hChC (by positivity)) (by positivity))
      hw hn (div_nonneg hK (by positivity)))
  have hb := norm_error_le χ L F y σ j (1-c) (1+c) R u (K/c^4) (K/c^4)
    (K/( |y|-R)^4*Hminus) (K/( |y|-R)^4*Hplus)
    (verticalWeight L F σ j u (1-c) y) (verticalWeight L F σ j u (1+c) y) hwa hwb
    (hvertical (1-c) (.inl rfl)) (hvertical (1+c) (.inr rfl))
    (by intro hu x hx;apply hhorizontal (-R) x Hminus hu (by simp [abs_of_nonneg hR])
          (by simpa [uIcc_of_le (show 1-c≤1+c by linarith)] using hx);exact hm hu x (by simpa [uIcc_of_le (show 1-c≤1+c by linarith)] using hx))
    (by intro hu x hx;apply hhorizontal R x Hplus hu (by simp [abs_of_nonneg hR])
          (by simpa [uIcc_of_le (show 1-c≤1+c by linarith)] using hx);exact hp hu x (by simpa [uIcc_of_le (show 1-c≤1+c by linarith)] using hx))
  apply hb.trans_eq
  have hab : |(1+c)-(1-c)|=2*c := by rw [show (1+c)-(1-c)=2*c by ring,abs_of_nonneg (by positivity)]
  by_cases hu : good u R <;> simp only [majorant,hu,ite_true,ite_false,hab] <;> dsimp [K] <;> ring

end DirichletWeylBound.AnisotropicPrincipalErrorWeight
