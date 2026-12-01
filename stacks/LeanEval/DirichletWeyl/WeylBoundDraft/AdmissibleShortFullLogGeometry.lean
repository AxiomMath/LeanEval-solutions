module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.TranslationProjectedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullLogGeometry

/-- Independent physical/scaled spectral chart with both true logarithmic AFE scales. -/
abbrev Domain := AdmissibleShortIndependentGeometry.Domain × (ℝ × ℝ)

def geometry (p : Domain) : ShortPacketJoint.Domain :=
  (p.2.1,p.2.2,0)+AdmissibleShortIndependentGeometry.base p.1

def multiplier (p : Domain) : ℂ := AdmissibleShortIndependentGeometry.multiplier p.1

def project (p : Domain) : Domain := (AdmissibleShortIndependentGeometry.project p.1,(0,0))

def shift (p : Domain) : Domain := (AdmissibleShortIndependentGeometry.shift p.1.2.2,p.2)

def offset (p : Domain) : ShortPacketJoint.Domain := (p.2.1,p.2.2,p.1.2.2)

lemma contDiff_geometry : ContDiff ℝ ∞ geometry :=
  ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)).add
    (AdmissibleShortIndependentGeometry.contDiff_base.comp contDiff_fst)

lemma contDiff_multiplier : ContDiff ℝ ∞ multiplier :=
  AdmissibleShortIndependentGeometry.contDiff_multiplier.comp contDiff_fst

lemma project_add_shift (p : Domain) : project p+shift p=p := by
  apply Prod.ext
  · exact AdmissibleShortIndependentGeometry.project_add_shift p.1
  · simp [project,shift]

lemma geometry_add_shift (p x : Domain) : geometry (x+shift p)=geometry x+offset p := by
  simp only [geometry,shift,Prod.fst_add,Prod.snd_add,AdmissibleShortIndependentGeometry.base_add_shift,offset]
  ext <;> simp <;> ring

lemma multiplier_add_shift (p x : Domain) : multiplier (x+shift p)=multiplier x := by
  exact AdmissibleShortIndependentGeometry.multiplier_add_shift x.1 p.1.2.2

/-- All genuine logarithmic-scale chart derivatives have fixed projected-compact bounds. -/
theorem exists_geometry_bound {K : Set Domain} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, 1 ≤ n → n ≤ N → ∀ p, project p∈K →
      ‖iteratedFDeriv ℝ n geometry p‖ ≤ D^n :=
  TranslationProjectedJets.exists_positive_bound contDiff_geometry hK project shift offset
    project_add_shift geometry_add_shift N

/-- The actual stationary multiplier is independent of both logarithmic AFE scales and w. -/
theorem exists_multiplier_bound {K : Set Domain} (hK : IsCompact K) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n ≤ N, ∀ p, project p∈K →
      ‖iteratedFDeriv ℝ n multiplier p‖ ≤ D :=
  TranslationProjectedJets.exists_invariant_bound contDiff_multiplier hK project shift
    project_add_shift multiplier_add_shift N

lemma geometry_third (p : Domain) : (geometry p).2.2=p.1.2.2 := by
  simp [geometry, AdmissibleShortIndependentGeometry.base]

lemma geometry_eq {Y₁ Y₂ : ℝ} (p : AdmissibleShortIndependentGeometry.Domain) :
    geometry (p,(Real.log Y₁,Real.log Y₂))=AdmissibleShortIndependentGeometry.geometry Y₁ Y₂ p := rfl

end DirichletWeylBound.AdmissibleShortFullLogGeometry
