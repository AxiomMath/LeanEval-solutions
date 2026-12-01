module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CrossLevelCuspCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalTranslation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePeriodicZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePeriodicZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistLevel
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwist

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalTwistCuspMeans
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspTailEnergy CuspNebentypus EffectiveNebentypus HyperbolicQuotient KloostermanCosets
variable {q : ℕ} [NeZero q]

/-- The same finite geometric twist, initially applied to the exact equivariant L² representative. -/
def transformed (χ : DirichletCharacter ℂ q) (f : DomainL2 q) : ℍ→ℂ :=
  GaussTwist.apply χ (representative χ f)

lemma measurable_transformed (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    Measurable (transformed χ f) := by
  unfold transformed GaussTwist.apply GaussTwist.sum
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro a _
  apply measurable_const.mul
  apply (measurable_representative χ f).comp
  simpa only [Rat.cast_div,Rat.cast_natCast] using
    (RationalTranslation.measure_preserving ((a.val:ℚ)/q)).measurable

lemma branch {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f∈CuspidalZeroModeClosed.closedSubmodule χ) (σ : KloostermanCosets.SL2) (a : ZMod q) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),∃k : ℕ,0<k ∧
      Function.Periodic (slice (q:=N) (fun z => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) σ y) (k:ℝ) ∧
      (∀s t,IntervalIntegrable (slice (q:=N) (fun z => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) σ y) volume s t) ∧
      (∫x in (0:ℝ)..(k:ℝ),slice (q:=N) (fun z => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) σ y x)=0 := by
  obtain ⟨δ,A,B,b,hA,hB,h⟩ := CrossLevelCuspCoordinates.rational_affine (q:=q) (N:=N)
    (RationalTranslation.matrix ((a.val:ℚ)/q)) (RationalTranslation.positive _) σ
  have ha : 0<(A:ℝ)/(B:ℝ) := div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  filter_upwards [AffinePeriodicZeroMean.ae_mul ha (OriginalCuspCommonPeriod.ae_period_zero χ f hf δ),
    ae_restrict_mem measurableSet_Ioi] with y hy hypos
  have he : slice (q:=N) (fun z => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) σ y=
      fun x => slice (q:=q) (representative χ f) δ ((A:ℝ)/B*y) ((A:ℝ)/B*x+b) := by
    funext x
    have hp := h x y hypos
    rw [RationalTranslation.point] at hp
    push_cast at hp
    exact congrArg (representative χ f) hp
  rw [he]
  exact ⟨B*OriginalCuspCommonPeriod.period q,Nat.mul_pos hB OriginalCuspCommonPeriod.period_pos,
    AffinePeriodicZeroMean.periodic hB hy.1 b,
    AffinePeriodicZeroMean.intervalIntegrable hy.2.1 ha.ne' b,
    AffinePeriodicZeroMean.integral_zero hA hB hy.1 hy.2.1 hy.2.2 b⟩

lemma trivial_nebentypus {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    nebentypus (1 : DirichletCharacter ℂ N) g=1 := by
  rw [nebentypus_apply,inv_one]
  have hu : IsUnit (g.val 1 1:ZMod N) := Gamma0Map_isUnit g
  rw [MulChar.one_apply hu,one_pow]

lemma zero_modes (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f∈CuspidalZeroModeClosed.closedSubmodule χ) :
    AEZeroMode (1 : DirichletCharacter ℂ (q*q)) (transformed χ f) := by
  intro i hs
  have hall := ae_all_iff.mpr (fun a : ZMod q => branch (N:=q*q) χ f hf (RationalCuspAtlas.matrix i) a)
  filter_upwards [hall,ae_restrict_mem measurableSet_Ioi] with y hy hypos
  let g : ZMod q→ℝ→ℂ := fun a => slice (q:=q*q)
    (fun z => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) (RationalCuspAtlas.matrix i) y
  let c : ZMod q→ℂ := fun a => (GaussTwist.tau χ⁻¹)⁻¹*χ⁻¹ a
  have he : slice (q:=q*q) (transformed χ f) (RationalCuspAtlas.matrix i) y=
      fun x => ∑a,c a*g a x := by
    funext x
    simp only [slice,transformed,GaussTwist.apply,GaussTwist.sum,Finset.mul_sum,mul_assoc,g,c]
  rw [he]
  apply FinitePeriodicZeroMean.weighted_sum g c hy
  rw [←he]
  apply OriginalAllCuspZeroMode.slice_periodic (1 : DirichletCharacter ℂ (q*q)) _ _ hs hypos
  intro γ z
  rw [trivial_nebentypus,one_mul]
  exact GaussTwistLevel.invariant χ (representative χ f) (representative_automorphic χ f) γ z

lemma ae_actual (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    transformed χ u.val=ᵐ[volume] OriginalGaussTwist.function χ u lam he := by
  have hh := ae_all_iff.mpr (fun a : ZMod q =>
    RationalTranslation.ae_translate ((a.val:ℚ)/q) (FrickeSmoothRepresentative.ae_eq χ u lam he hc))
  filter_upwards [hh] with z hz
  simp only [transformed,OriginalGaussTwist.function,GaussTwist.apply,GaussTwist.sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := hz a
  push_cast at h
  exact h

lemma actual_zero_modes (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    AEZeroMode (1 : DirichletCharacter ℂ (q*q)) (OriginalGaussTwist.function χ u lam he) :=
  (aeZeroMode_congr _ (measurable_transformed χ u.val) (OriginalGaussTwist.continuous χ u lam he).measurable
    (ae_actual χ u lam he hc)).mp (zero_modes χ u.val hc)

end DirichletWeylBound.ClassicalTwistCuspMeans
