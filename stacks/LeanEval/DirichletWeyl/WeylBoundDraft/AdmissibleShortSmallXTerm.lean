module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompleteSumBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmallXTerm
open Complex Real MeasureTheory Set CoupledPoissonWeight DyadicRescale NormalizedMinusEstimate DyadicPoisson
open scoped FourierTransform

/-- Actual unit profile for either original sign. -/
def unit {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ Y₁ Y₂ X : ℝ) : Space→ℂ :=
  if b then AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X
  else AdmissibleShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X

lemma unit_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ Y₁ Y₂ X : ℝ)(u : Space) :
    unit χ b T Δ Y₁ Y₂ X u=(profile u:ℂ)*AdmissibleShortTransform.transform χ b T Δ
      (Y₁*u 0) (Y₂*(u 1*u 2)) (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)) := by cases b <;> rfl

/-- Both signs at every Fourier frequency, uniformly down to X approaching zero.
The constant precedes conductor, character, AFE lengths and Fourier frequency. -/
theorem exists_unit_bound (δ B : ℝ)(hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ Y₁ Y₂ X : ℝ),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<X → X<4 →
      ∀ξ : Space,‖𝓕 (unit χ b T Δ Y₁ Y₂ X) ξ‖≤C*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortSmallXTransform.exists_bound δ B hδ
  refine ⟨AdmissibleShortZeroSupport.mass*C,mul_pos AdmissibleShortZeroSupport.mass_pos hC,?_⟩
  intro q χ b T Δ Y₁ Y₂ X hT hΔ hDT hY₁ hY₂ hX hx ξ
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hsmall : X<T/(16*Real.pi) := by
    apply (lt_div_iff₀ (by positivity : 0<16*Real.pi)).mpr
    nlinarith [Real.pi_pos]
  have hb (u : Space)(hu : profile u≠0) :
      ‖AdmissibleShortTransform.transform χ b T Δ (Y₁*u 0) (Y₂*(u 1*u 2))
        (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))‖≤C*T^(-B) := by
    have hp := RescaledMinusJets.profile_support hu
    have h0 : 0<u 0 := by linarith [(hp 0).1]
    have h1 : 0<u 1 := by linarith [(hp 1).1]
    have h2 : 0<u 2 := by linarith [(hp 2).1]
    exact hc χ b T Δ _ _ _ hT1 hΔ hDT (by positivity) (by positivity) (by positivity)
      (AdmissibleShortZeroSupport.small_argument hT0 hX hsmall hu)
  simp_rw [show unit χ b T Δ Y₁ Y₂ X=fun u=>(profile u:ℂ)*AdmissibleShortTransform.transform χ b T Δ
    (Y₁*u 0) (Y₂*(u 1*u 2)) (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)) from funext (unit_eq χ b T Δ Y₁ Y₂ X)]
  exact (AdmissibleShortZeroSupport.fourier_bound _ (by positivity) hb ξ).trans_eq (by ring)

/-- Exact primal dyadic rescaling retains only sqrt(volumeScale), and no inverse power of X. -/
theorem exists_weight_bound (δ B : ℝ)(hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T → 0<d → 0<c → argumentScale n c<4 →
      ∀m : Fin 3→ℝ,‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (TriplePhaseFourier.frequency c m)‖≤
        C*Real.sqrt (volumeScale n)*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := exists_unit_bound δ B hδ
  refine ⟨C,hC,?_⟩
  intro q inst χ b T Δ d c n hT hΔ hDT hd hc0 hX m
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hY₁ : 0<firstScale q n := by unfold firstScale;exact div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX0 : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc0
  have hnorm : ‖(Real.sqrt (volumeScale n):ℂ)‖=Real.sqrt (volumeScale n) := Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hb := hc χ b T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) hT hΔ hDT hY₁ hY₂ hX0 hX
    (TriplePhaseFourier.frequency 1 (fun i=>m i*scales n i/c))
  cases b
  · rw [AdmissibleShortSpatialIdentity.fourier_scale,norm_mul,hnorm]
    exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)
  · rw [AdmissibleShortMinusSpatialIdentity.fourier_scale,norm_mul,hnorm]
    exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Genuine original Poisson term at every integer frequency. The complete-sum normalization
cancels its crude modulus bound; no frequency compactness or projected-tail premise occurs. -/
theorem exists_term_bound (δ B : ℝ)(hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T → 0<d → argumentScale n ((q*r:ℕ):ℝ)<4 →
      ∀m : HOctantPoisson.Frequency,‖AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b m‖≤
        C*Real.sqrt (volumeScale n)*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := exists_weight_bound δ B hδ
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ b T Δ d n hT hΔ hDT hd hX m
  have hfreq : TriplePhaseFourier.frequency ((q*r:ℕ):ℝ) (fun i=>(m i:ℝ))=
      MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m := by ext i;change (m i:ℝ)/_=(_⁻¹)*(m i:ℝ);ring
  apply (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n b m).trans
  rw [←hfreq]
  exact hc q χ b T Δ d ((q*r:ℕ):ℝ) n hT hΔ hDT hd (by exact_mod_cast NeZero.pos (q*r)) hX _

end DirichletWeylBound.AdmissibleShortSmallXTerm
