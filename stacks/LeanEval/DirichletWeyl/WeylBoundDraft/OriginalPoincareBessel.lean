module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspModeClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareBessel
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open CuspNebentypus CuspFourierMode PoincareDomainL2 OriginalPoincareCoefficient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

lemma singular_one (χ : DirichletCharacter ℂ q) : Singular χ (1 : KloostermanCosets.SL2) := by
  rw [singular_iff,multiplier_formula]
  simp

/-- Literal square-root normalized original K profile; no spectral parameter restriction. -/
def profile (ν : ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  (Real.sqrt y:ℂ)*BesselK.K ν (2*Real.pi*|(n:ℝ)| *y)

/-- The actual vertical transform supplied by compact Poincare unfolding. -/
def transform (ν : ℂ) (n : ℤ) (φ : ℝ→ℂ) : ℂ :=
  ∫y in Set.Ioi (0:ℝ),φ y/(y:ℂ)^2*conj (profile ν n y)

lemma continuousOn_profile (ν : ℂ) {n : ℤ} (hn : n≠0) :
    ContinuousOn (profile ν n) (Set.Ioi (0:ℝ)) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have ha : 0<2*Real.pi*|(n:ℝ)| := mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hnR)
  apply (show ContinuousOn (BesselKSpatialJets.radial ν (2*Real.pi*|(n:ℝ)|)) (Set.Ioi 0) from
    fun y hy => (BesselKSpatialJets.hasDerivAt_radial ν ha hy).continuousAt.continuousWithinAt).congr
  intro y hy
  exact (BesselKSpatialJets.radial_eq ν _ hy).symm

lemma integrable_transform (ν : ℂ) {n : ℤ} (hn : n≠0)
    (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Set.Icc a b) :
    IntegrableOn (fun y => φ y/(y:ℂ)^2*conj (profile ν n y)) (Set.Ioi (0:ℝ)) := by
  have hc : ContinuousOn (fun y : ℝ => φ y/(y:ℂ)^2*conj (profile ν n y)) (Set.Icc a (max a b)) := by
    apply ContinuousOn.mul
    · apply hφ.continuousOn.div (by fun_prop)
      intro y hy
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ha.trans_le hy.1).ne')
    · exact (continuousOn_profile ν hn).star.mono (fun y hy => ha.trans_le hy.1)
  apply (ContinuousOn.integrableOn_compact isCompact_Icc hc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hz : φ y=0 := by
    by_contra hn
    exact hy.2 ⟨(hs hn).1,(hs hn).2.trans (le_max_right a b)⟩
  simp only [hz,zero_div,zero_mul]

/-- Original eigenvectors admit a single genuine family of infinity Fourier coefficients. -/
theorem exists_coefficients (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (ν : ℂ) (hν : ν^2=1/4-(lam:ℂ)) :
    ∃ρ : ℤ→ℂ,∀n : ℤ,n≠0 →
      mode χ u.val 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun y => ρ n*profile ν n y) := by
  classical
  have h (n : ℤ) (hn : n≠0) := OriginalCuspModeClassification.classify χ u lam he 1
    (singular_one χ) n hn ν hν
  choose ρ hρ using h
  exact ⟨fun n => if hn : n≠0 then ρ n hn else 0,fun n hn => by simpa [hn,profile] using hρ n hn⟩

/-- Exact K-transform coefficient, preserving conjugation of the negative-phase Fourier mode. -/
theorem inner_eq_transform (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (ν : ℂ) (n : ℤ) (ρ : ℂ)
    (hρ : mode χ F 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun y => ρ*profile ν n y))
    (φ : ℝ→ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Set.Icc a b) :
    inner ℂ F (value χ n φ hφ ha hs)=conj ρ*transform ν n φ := by
  rw [inner_eq_mode χ F n φ hφ ha hs,transform,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hρ] with y hy
  rw [hy,map_mul]
  ring

end DirichletWeylBound.OriginalPoincareBessel
