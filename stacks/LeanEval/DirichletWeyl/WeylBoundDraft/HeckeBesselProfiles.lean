module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeckeBesselProfiles
open MeasureTheory OriginalPoincareBessel

/-- Cancellation of the actual K profile follows from its proved nonzero positive tail. -/
lemma cancel_profile (ν : ℂ) {n : ℤ} (hn : n≠0) {a b : ℂ}
    (he : (fun y => a*profile ν n y) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => b*profile ν n y)) : a=b := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hc : 0 < 2*Real.pi*|(n:ℝ)| := by positivity
  obtain ⟨Y,hY,hne⟩ := BesselKGrowingCompanion.exists_nonzero_tail ν hc
  have ht := he.filter_mono (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hY.le) le_rfl))
  obtain ⟨y,hy,heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp : volume (Set.Ioi Y) ≠ 0) ht
  apply mul_right_cancel₀ (hne y hy.le)
  rw [BesselKSpatialJets.radial_eq ν _ (hY.trans hy)]
  exact heq

/-- Exact frequency-height cancellation for the finite Hecke branch. -/
lemma finite_profile (ν : ℂ) (p : ℕ) (hp : 0 < p) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (Real.sqrt p:ℂ)*profile ν ((p:ℤ)*n) (y/p)=profile ν n y := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := hpR.ne'
  have hs : Real.sqrt (p:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
  have harg : 2*Real.pi*|(((p:ℤ)*n:ℤ):ℝ)| *(y/p)=2*Real.pi*|(n:ℝ)| *y := by
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hpR]
    field_simp
  have hsq : Real.sqrt (p:ℝ)*Real.sqrt (y/p)=Real.sqrt y := by
    rw [Real.sqrt_div hy.le]
    field_simp
  unfold profile
  rw [harg,← mul_assoc,← Complex.ofReal_mul,hsq]

/-- Exact frequency-height cancellation for the infinite Hecke branch. -/
lemma infinite_profile (ν : ℂ) (p : ℕ) (hp : 0 < p) (n : ℤ) (y : ℝ) :
    (Real.sqrt p:ℂ)⁻¹*profile ν n ((p:ℝ)*y)=profile ν ((p:ℤ)*n) y := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hs : (Real.sqrt p:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpR).ne'
  have harg : 2*Real.pi*|(n:ℝ)| *((p:ℝ)*y)=2*Real.pi*|(((p:ℤ)*n:ℤ):ℝ)| *y := by
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hpR]
    ring
  unfold profile
  rw [harg,Real.sqrt_mul hpR.le,Complex.ofReal_mul,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ hs,one_mul]

end DirichletWeylBound.HeckeBesselProfiles
