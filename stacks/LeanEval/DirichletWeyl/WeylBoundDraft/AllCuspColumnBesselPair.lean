module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnBesselCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnBesselPair
open Classical Complex MeasureTheory Set AllCuspLogPackets AllCuspNormalizedContinuation
open BinaryThetaFourierCoefficients PoincareUnfolding CuspFourierPhase
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma coordinate_pair (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (s : ℂ)
    {y : ℝ} (hy : 0<y) (x : ℝ) :
    conj (coordinateSeedPair n φ (fun z=>column χ j z s) x y)=
      conj (φ y)/(y:ℂ)^2*(phase (-n) x*column χ j (point y hy x) s) := by
  change conj (φ y*phase n x*conj (column χ j (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) s)/(y:ℂ)^2)=_
  rw [map_div₀,map_mul,map_mul,conj_phase,conj_conj,map_pow,conj_ofReal,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy]
  change conj (φ y)*phase (-n) x*column χ j (point y hy x) s/(y:ℂ)^2=_
  ring

/-- The literal original parabolic pair is the genuine vertical integral of its Fourier mode. -/
lemma pair_integral (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (s : ℂ) :
    AllCuspParabolicColumnPair.pair χ j n φ s=
      ∫y in Ioi (0:ℝ),conj (φ y)/(y:ℂ)^2*
        UnitIntervalFourier.coeff (fun x=>column χ j (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) s) n := by
  rw [AllCuspParabolicCoordinates.pair_coordinates χ j n φ hφ ha hs s]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp_rw [coordinate_pair χ j n φ s hy]
  have hp (x : ℝ) : UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)=point y hy x :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy
  simp_rw [hp]
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),←integral_Ico_eq_integral_Ioc,
    UnitIntervalFourier.coeff,integral_const_mul]

/-- Actual original compact parabolic pairing equals the full finite arithmetic coefficient times
its genuine original K transform, with first-slot conjugation retained. -/
lemma pair_transform (j : SingularCusp χ) {n : ℤ} (hn : n≠0) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (s : ℂ) :
    AllCuspParabolicColumnPair.pair χ j n φ s=
      AllCuspColumnBesselCoefficient.amplitude χ j s n hn*
        conj (OriginalPoincareBessel.transform (s-1/2) n φ) := by
  rw [pair_integral χ j n φ hφ ha hs s,OriginalPoincareBessel.transform,←integral_conj,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hp (x : ℝ) : UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)=point y hy x :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy
  simp_rw [hp]
  rw [AllCuspColumnBesselCoefficient.coefficient χ j hy s hn]
  simp only [map_mul,map_div₀,map_pow,conj_ofReal,conj_conj]
  ring

lemma parabolic_coefficient (j : SingularCusp χ) {n : ℤ} (hn : n≠0)
    (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) (t : ℝ) :
    AllCuspParabolicAdjoint.coefficient χ j n φ t=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹*
        conj (AllCuspColumnBesselCoefficient.amplitude χ j (EisensteinCriticalDomain.criticalPoint t) n hn)*
          OriginalPoincareBessel.transform (Complex.I*(t:ℂ)) n φ := by
  rw [AllCuspParabolicAdjoint.coefficient,pair_transform χ j hn φ hφ ha hs,map_mul,conj_conj]
  have he : EisensteinCriticalDomain.criticalPoint t-1/2=Complex.I*(t:ℂ) := by
    unfold EisensteinCriticalDomain.criticalPoint
    ring
  rw [he]
  ring

end DirichletWeylBound.AllCuspColumnBesselPair
