module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SplitRayDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SplitRaySymmetry
open UpperHalfPlane Complex MeasureTheory Set
open OriginalSplitCoordinates TernaryThetaRamifiedSplitPeriod
open EffectiveNebentypus AutomorphicLaplacian

lemma ray_J (s : ℝ) {y : ℝ} (hy : 0<y) : UpperHalfPlane.J • ray s y=ray (-s) y := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul]
  apply Complex.ext
  · change -(ray s y).re=(ray (-s) y).re
    rw [ray_re s hy,ray_re (-s) hy]
    ring
  · simp only [Complex.neg_im,Complex.conj_im,neg_neg]
    change (ray s y).im=(ray (-s) y).im
    rw [ray_im s hy,ray_im (-s) hy]

lemma ray_coe (s : ℝ) {y : ℝ} (hy : 0<y) :
    (ray s y:ℂ)=((s*y:ℝ):ℂ)+(y:ℂ)*Complex.I := by
  apply Complex.ext
  · change (ray s y).re=_
    rw [ray_re s hy]
    simp
  · change (ray s y).im=_
    rw [ray_im s hy]
    simp

lemma fricke_ray (N : ℕ) [NeZero N] (s : ℝ) {y : ℝ} (hy : 0<y) :
    FrickeMatrix.W N • ray s y=ray (-s) (1/((N:ℝ)*(1+s^2)*y)) := by
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hs : 0<1+s^2 := by positivity
  have ht : 0<1/((N:ℝ)*(1+s^2)*y) := by positivity
  apply UpperHalfPlane.ext
  rw [FrickeMatrix.coe_smul,ray_coe s hy,ray_coe (-s) ht]
  have hNc : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hyc : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsc : 1+(s:ℂ)^2≠0 := by exact_mod_cast hs.ne'
  have hzc : ((s*y:ℝ):ℂ)+(y:ℂ)*Complex.I≠0 := by
    rw [←ray_coe s hy]
    exact UpperHalfPlane.ne_zero _
  have hsi : (s:ℂ)+Complex.I≠0 := by
    intro hz
    have h := congrArg Complex.im hz
    norm_num at h
  push_cast at hzc ⊢
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma rayPeriod_parity (F : ℍ→ℂ) (c : ℂ)
    (hp : ∀z : ℍ,F (UpperHalfPlane.J • z)=c*F z) (s : ℝ) :
    rayPeriod F (-s)=c*rayPeriod F s := by
  unfold rayPeriod
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [←ray_J s hy,hp]
  ring

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_ray_integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (s : ℝ) :
    IntegrableOn (fun y : ℝ=>(y:ℂ)⁻¹*OriginalGaussTwist.function χ u lam he (ray s y)) (Ioi 0) :=
  SplitRayDecay.integrable_ray _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) s

/-- The original reflection eigenvalue is the self-inversion sign on EACH slanted ray.
The exact Mellin conductor scale is q*sqrt(1+s²). -/
lemma actual_self_inversion (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val)
    (s : ℝ) {y : ℝ} (hy : 0<y) :
    OriginalGaussTwist.function χ u lam he (ray s (1/((q:ℝ)^2*(1+s^2)*y)))=
      c*OriginalGaussTwist.function χ u lam he (ray s y) := by
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0<1+s^2 := by positivity
  have ht : 0<1/((q:ℝ)^2*(1+s^2)*y) := by positivity
  have hf := OriginalGaussTwistSymmetry.fricke χ u lam he hc (ray s y)
  rw [fricke_ray (q*q) s hy] at hf
  have hf' : OriginalGaussTwist.function χ u lam he (ray (-s) (1/((q:ℝ)^2*(1+s^2)*y)))=
      χ (-1)*OriginalGaussTwist.function χ u lam he (ray s y) := by
    simpa only [Nat.cast_mul,pow_two] using hf
  have hp := OriginalGaussTwistSymmetry.parity χ u lam he hc c hR
    (ray (-s) (1/((q:ℝ)^2*(1+s^2)*y)))
  rw [ray_J (-s) ht,neg_neg,hf'] at hp
  calc
    _=(χ (-1)*c)*(χ (-1)*OriginalGaussTwist.function χ u lam he (ray s y)) := hp
    _=χ (-1)^2*(c*OriginalGaussTwist.function χ u lam he (ray s y)) := by ring
    _=_ := by rw [CharacterMellinParity.square χ,one_mul]

lemma actual_rayPeriod_parity (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val) (s : ℝ) :
    rayPeriod (OriginalGaussTwist.function χ u lam he) (-s)=
      (χ (-1)*c)*rayPeriod (OriginalGaussTwist.function χ u lam he) s :=
  rayPeriod_parity _ _ (OriginalGaussTwistSymmetry.parity χ u lam he hc c hR) s

lemma actual_odd_rayPeriod_zero (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hχ : χ (-1)= -1) (hR : OriginalReflection.operator χ u.val=u.val) :
    rayPeriod (OriginalGaussTwist.function χ u lam he) 0=0 := by
  have hp := actual_rayPeriod_parity χ u lam he hc 1
    (by simpa only [one_smul] using hR) 0
  rw [neg_zero,hχ,mul_one,neg_one_mul] at hp
  have h2 : (2:ℂ)*rayPeriod (OriginalGaussTwist.function χ u lam he) 0=0 := by
    linear_combination hp
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end DirichletWeylBound.SplitRaySymmetry
