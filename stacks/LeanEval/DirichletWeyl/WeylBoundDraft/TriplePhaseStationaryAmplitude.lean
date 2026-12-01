module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryJacobian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonDomination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseStationaryAmplitude
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryMap TriplePhaseStationaryCalculus
open TriplePhaseStationaryJacobian CoupledPoissonDomination
abbrev Param := Fin 3 → ℝ
abbrev Config := Param × Vector

def parameterBox : Set Param := Icc (fun _ => 1/8) (fun _ => 8)
def sourceBox : Set Vector := box (fun _ => 1/2) (fun _ => 2)
def safe (a : Param) : Param := ![positiveClip (1/16) (a 0),a 1,a 2]
def sideA (p : Config) : ℝ := side1 (safe p.1) p.2
def sideB (p : Config) : ℝ := side2 (safe p.1) p.2
def smoothRoot (p : Config) : ℝ := p.2 0/Real.sqrt (safe p.1 0)+
  Real.sqrt (positiveClip (1/4) (sideA p)*positiveClip (1/4) (sideB p))/(safe p.1 0)
def smoothInverse (p : Config) : Vector := WithLp.toLp 2 ![(smoothRoot p)^2,sideA p,sideB p]
def multiplier (p : Config) : ℂ :=
  ((Real.smoothTransition (4*smoothRoot p-1)*4*Real.sqrt (safe p.1 0)*smoothRoot p : ℝ) : ℂ)
def transformed (a : Param) (f : Vector → ℂ) (z : Vector) : ℂ := multiplier (a,z)*f (smoothInverse (a,z))

lemma safe_zero_pos (a : Param) : 0<safe a 0 := by
  have h := positiveClip_lower (by norm_num : (0 : ℝ)<1/16) (a 0)
  change 0<positiveClip (1/16) (a 0)
  linarith

lemma safe_eq {a : Param} (ha : 1/16≤a 0) : safe a=a := by
  funext i
  fin_cases i
  · exact positiveClip_eq (by norm_num) ha
  · rfl
  · rfl

lemma parameter_lower {a : Param} (ha : a ∈ parameterBox) : 1/16≤a 0 := by
  have h : (1/8 : ℝ)≤a 0 := ha.1 0
  linarith

lemma contDiff_safe0 : ContDiff ℝ ∞ (fun p : Config => safe p.1 0) := by
  exact (contDiff_positiveClip (1/16)).comp ((contDiff_apply ℝ (fun _ => ℝ) 0).comp contDiff_fst)

lemma contDiff_sideA : ContDiff ℝ ∞ sideA := by
  have h1 : ContDiff ℝ ∞ (fun p : Config => p.1 2) := (contDiff_apply ℝ (fun _ => ℝ) 2).comp contDiff_fst
  have hz (i : Fin 3) : ContDiff ℝ ∞ (fun p : Config => p.2 i) := (contDiff_piLp_apply 2).comp contDiff_snd
  exact (contDiff_safe0.mul h1).add ((contDiff_safe0.sqrt (fun p => (safe_zero_pos p.1).ne')).mul ((hz 1).add (hz 2)))

lemma contDiff_sideB : ContDiff ℝ ∞ sideB := by
  have h1 : ContDiff ℝ ∞ (fun p : Config => p.1 1) := (contDiff_apply ℝ (fun _ => ℝ) 1).comp contDiff_fst
  have hz (i : Fin 3) : ContDiff ℝ ∞ (fun p : Config => p.2 i) := (contDiff_piLp_apply 2).comp contDiff_snd
  exact (contDiff_safe0.mul h1).add ((contDiff_safe0.sqrt (fun p => (safe_zero_pos p.1).ne')).mul ((hz 1).sub (hz 2)))

lemma clipped_side_pos (r : ℝ) : 0<positiveClip (1/4) r := by
  have h := positiveClip_lower (by norm_num : (0 : ℝ)<1/4) r
  linarith

lemma contDiff_smoothRoot : ContDiff ℝ ∞ smoothRoot := by
  have h0 : ContDiff ℝ ∞ (fun p : Config => p.2 0) := (contDiff_piLp_apply 2).comp contDiff_snd
  have hb := contDiff_safe0.sqrt (fun p => (safe_zero_pos p.1).ne')
  have hA := (contDiff_positiveClip (1/4)).comp contDiff_sideA
  have hB := (contDiff_positiveClip (1/4)).comp contDiff_sideB
  have hP := (hA.mul hB).sqrt (fun p => (mul_pos (clipped_side_pos _) (clipped_side_pos _)).ne')
  exact (h0.div hb (fun p => (Real.sqrt_pos.mpr (safe_zero_pos p.1)).ne')).add
    (hP.div contDiff_safe0 (fun p => (safe_zero_pos p.1).ne'))

lemma contDiff_smoothInverse : ContDiff ℝ ∞ smoothInverse := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_smoothRoot.pow 2
  · exact contDiff_sideA
  · exact contDiff_sideB

lemma contDiff_multiplier : ContDiff ℝ ∞ multiplier := by
  have h : ContDiff ℝ ∞ (fun p : Config => Real.smoothTransition (4*smoothRoot p-1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_smoothRoot).sub contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp (((h.mul contDiff_const).mul
    (contDiff_safe0.sqrt (fun p => (safe_zero_pos p.1).ne'))).mul contDiff_smoothRoot)

lemma contDiff_transformed (a : Param) {f : Vector → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (transformed a f) := by
  have hp : ContDiff ℝ ∞ (fun z : Vector => (a,z)) := contDiff_const.prodMk contDiff_id
  exact (contDiff_multiplier.comp hp).mul (hf.comp (contDiff_smoothInverse.comp hp))

lemma smoothRoot_eq {a : Param} (ha : 1/16≤a 0) {z : Vector}
    (h1 : 1/4≤side1 a z) (h2 : 1/4≤side2 a z) : smoothRoot (a,z)=root0 a z := by
  simp only [smoothRoot,sideA,sideB,safe_eq ha]
  rw [positiveClip_eq (by norm_num) h1,positiveClip_eq (by norm_num) h2]
  rfl

lemma smoothInverse_eq {a : Param} (ha : 1/16≤a 0) {z : Vector}
    (h1 : 1/4≤side1 a z) (h2 : 1/4≤side2 a z) : smoothInverse (a,z)=inverse a z := by
  simp only [smoothInverse,smoothRoot_eq ha h1 h2,sideA,sideB,safe_eq ha]
  rfl

lemma smooth_sides {a : Param} (ha : 1/16≤a 0) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) {z : Vector} (hz : f (smoothInverse (a,z))≠0) :
    1/2≤side1 a z ∧ 1/2≤side2 a z := by
  have h := hf hz
  constructor
  · have hh : (1/2 : ℝ)≤sideA (a,z) := (h 1).1
    simpa only [sideA,safe_eq ha] using hh
  · have hh : (1/2 : ℝ)≤sideB (a,z) := (h 2).1
    simpa only [sideB,safe_eq ha] using hh

lemma transformed_support_target {a : Param} (ha : 1/16≤a 0) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) : Function.support (transformed a f) ⊆ target a := by
  intro z hz
  have hn := mul_ne_zero_iff.mp hz
  have hside := smooth_sides ha hf hn.2
  have hroot := smoothRoot_eq ha (z := z) (by linarith [hside.1]) (by linarith [hside.2])
  have hτ : Real.smoothTransition (4*smoothRoot (a,z)-1)≠0 := by
    intro h
    apply hn.1
    simp [multiplier,h]
  have hr : 0<smoothRoot (a,z) := by
    by_contra h
    have hh : 4*smoothRoot (a,z)-1≤0 := by linarith
    exact hτ (Real.smoothTransition.zero_of_nonpos hh)
  exact ⟨by linarith [hside.1],by linarith [hside.2],by rwa [← hroot]⟩

/-- On its exact open domain the globally smooth amplitude equals the real Jacobian amplitude. -/
lemma transformed_eq {a : Param} (ha : 1/16≤a 0) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) {z : Vector} (hz : z ∈ target a) :
    transformed a f z=(jacobian a z : ℂ)*f (inverse a z) := by
  by_cases hs : (1/4≤side1 a z ∧ 1/4≤side2 a z)
  · rw [transformed,smoothInverse_eq ha hs.1 hs.2]
    by_cases hfz : f (inverse a z)=0
    · simp [hfz]
    have hbox := hf hfz
    have hr : (1/2 : ℝ)≤root0 a z := by
      have hh : (1/2 : ℝ)≤(root0 a z)^2 := (hbox 0).1
      nlinarith [hz.2.2]
    have hτ : Real.smoothTransition (4*root0 a z-1)=1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [multiplier,smoothRoot_eq ha hs.1 hs.2]
    simp only [safe_eq ha,hτ,one_mul,jacobian]
  · have hzero : f (inverse a z)=0 := by
      by_contra hn
      have hb := hf hn
      apply hs
      constructor
      · have h := (hb 1).1
        change (1/2 : ℝ)≤side1 a z at h
        linarith
      · have h := (hb 2).1
        change (1/2 : ℝ)≤side2 a z at h
        linarith
    have hgzero : f (smoothInverse (a,z))=0 := by
      by_contra hn
      have hb := smooth_sides ha hf hn
      exact hs ⟨by linarith [hb.1],by linarith [hb.2]⟩
    simp [transformed,hzero,hgzero]

lemma support_transformed_image {a : Param} (ha : 1/16≤a 0) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) : Function.support (transformed a f) ⊆ chart a '' sourceBox := by
  intro z hz
  have ht := transformed_support_target ha hf hz
  have hn : f (inverse a z)≠0 := by
    intro h
    apply hz
    rw [transformed_eq ha hf ht,h,mul_zero]
  refine ⟨inverse a z,hf hn,?_⟩
  exact chart_inverse (by linarith) ht

lemma compact_transformed {a : Param} (ha : 1/16≤a 0) {f : Vector → ℂ}
    (hf : Function.support f ⊆ sourceBox) : HasCompactSupport (transformed a f) :=
  HasCompactSupport.of_support_subset_isCompact ((isCompact_box _ _).image (continuous_chart a))
    (support_transformed_image ha hf)

end DirichletWeylBound.TriplePhaseStationaryAmplitude
