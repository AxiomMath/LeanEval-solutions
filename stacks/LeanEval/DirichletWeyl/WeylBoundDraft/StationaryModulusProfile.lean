module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpatialJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StationaryModulusProfile
open Complex Real MeasureTheory Set ProductMellin RescaledFourierProfile
open scoped ContDiff

/-- The smooth inverse-square correction supplying the exact physical modulus normalization. -/
def weight (F : FourSpace → ℂ) (z : FourSpace) : ℂ :=
  (FourierProfileGeometry.reciprocal z : ℂ)^2*F z

theorem contDiff_weight {F : FourSpace → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (weight F) :=
  ((Complex.ofRealCLM.contDiff.comp FourierProfileGeometry.contDiff_reciprocal).pow 2).mul hF

theorem support_weight {F : FourSpace → ℂ}
    (hs : Function.support F ⊆ FourierProfileGeometry.box) :
    Function.support (weight F) ⊆ FourierProfileGeometry.box := by
  intro z hz
  exact hs (mul_ne_zero_iff.mp hz).2

theorem weight_eq {F : FourSpace → ℂ} (hs : Function.support F ⊆ FourierProfileGeometry.box)
    (z : FourSpace) : weight F z = F z/(z 3 : ℂ)^2 := by
  by_cases hz : F z = 0
  · simp [weight,hz]
  · have he := FourierProfileGeometry.denominator_eq (hs hz)
    simp only [weight,FourierProfileGeometry.reciprocal,he,ofReal_inv,inv_pow,div_eq_mul_inv]
    ring

/-- Exact physical identity, including zero outside the positive support box. -/
theorem physical_weight {q : ℕ} [NeZero q] (M : Fin 3 → ℝ) {C : ℝ} (hC : C ≠ 0)
    {F : FourSpace → ℂ} (hs : Function.support F ⊆ FourierProfileGeometry.box) (x : FourSpace) :
    MellinScaling.dilate (physicalScales q M C) (weight F) x/(C : ℂ)^2 =
      MellinScaling.dilate (physicalScales q M C) F x/(((q : ℝ)*x 3 : ℝ) : ℂ)^2 := by
  rw [MellinScaling.dilate,weight_eq hs]
  change F (MellinScaling.scalePoint (physicalScales q M C) x)/((x 3/(C/(q:ℝ)) : ℝ) : ℂ)^2/(C:ℂ)^2 = _
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC
  by_cases hx : x 3 = 0
  · simp [hx,MellinScaling.dilate]
  · have hxc : (x 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    push_cast
    dsimp only [MellinScaling.dilate]
    field_simp

/-- Multiplication by this fixed smooth factor retains every finite uniform jet bound. -/
theorem exists_jet_bound (N : ℕ) : ∃ D : ℝ, 0 < D ∧
    ∀ (F : FourSpace → ℂ), ContDiff ℝ ∞ F → Function.support F ⊆ FourierProfileGeometry.box →
    ∀ U : ℝ, 0 ≤ U →
    (∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ j F z‖ ≤ U) →
    ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j (weight F) z‖ ≤ D*U := by
  have hg : ContDiff ℝ ∞ (fun z : FourSpace => (FourierProfileGeometry.reciprocal z : ℂ)^2) :=
    (Complex.ofRealCLM.contDiff.comp FourierProfileGeometry.contDiff_reciprocal).pow 2
  obtain ⟨B,hB,hb⟩ := CompactJetBounds.exists_jet_bound hg FourierProfileGeometry.compact_box N
  refine ⟨2^N*B,by positivity,?_⟩
  intro F hF hs U hU hj
  apply CompactJetBounds.jet_bound_global FourierProfileGeometry.compact_box.isClosed
    (support_weight hs) (by positivity) N
  intro j hjN z hz
  have hh := FourierProfileCalculus.mul_jet_bound hg hF (A := B) (by linarith) hU
    (S := 1) zero_le_one j z
    (fun i hi => by simpa using hb i (hi.trans hjN) z hz)
    (fun i hi => by simpa using hj i (hi.trans hjN) z hz)
  simp only [one_pow,mul_one] at hh
  apply hh.trans
  change 2^j*B*U ≤ 2^N*B*U
  gcongr
  norm_num

/-- The actual radial Mellin bound with the original amplitude size and no new scale loss. -/
theorem exists_vertical_bound {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (F : FourSpace → ℂ), ContDiff ℝ ∞ F → Function.support F ⊆ FourierProfileGeometry.box →
    ∀ U : ℝ, 0 ≤ U →
    (∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ j F z‖ ≤ U) →
    ∀ σ ∈ K, ∀ t : FourSpace, (1+‖t‖)^N*‖verticalSpectrum (weight F) σ t‖ ≤ D*U := by
  obtain ⟨B,hB,hb⟩ := exists_jet_bound N
  obtain ⟨D,hD,hd⟩ := MellinSpatialJets.exists_vertical_bound (fun _ : Fin 4 => 1/2)
    (fun _ => 2) (by intro i;norm_num) hK N
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro F hF hs U hU hj σ hσ t
  exact (hd (weight F) (contDiff_weight hF) (support_weight hs) (B*U) (mul_nonneg hB.le hU)
    (fun j hjN z _ => hb F hF hs U hU hj j hjN z) σ hσ t).trans_eq (by ring)

end DirichletWeylBound.StationaryModulusProfile
