module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelfFrickeCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinParitySelection
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2CompletionAdapter
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedFrickeCompletion
open Complex UpperHalfPlane MeasureTheory Set Filter Asymptotics
open CompactQuotientGreen SelfFrickeProfiles
open scoped Topology ContDiff

/-- Exact rho1/2 and I*rho1 Mellin normalizations, with the odd inverse-pi factor retained. -/
def scale (Q : ℝ) (ρ : ℂ) (δ : Bool) : ℂ :=
  if δ then MaassMellinNormalization.oddScale Q ρ else MaassMellinNormalization.evenScale Q ρ

def normalized (F : ℍ → ℂ) (Q : ℝ) (ρ : ℂ) (δ : Bool) (s : ℂ) : ℂ :=
  scale Q ρ δ*MaassMellinCompletion.completed (SelfFrickeCompletion.profile F δ) Q s

/-- Scalar normalization and actual twist-parity selection turn the Fricke sign into original parity.
Generic identity and decay premises are explicit here; the original Gauss consumer constructs them. -/
theorem analytic {q : ℕ} [NeZero q] {F : ℍ → ℂ} {ε c : ℂ} (hε : ε^2=1) (hc : c^2=1)
    (hs : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hi : ∀ z, F (FrickeMatrix.W (q*q) • z)=ε*F z)
    {a : ℝ} (ha : 0<a)
    (haxis : axis F =O[atTop] (fun y : ℝ => Real.exp (-a*y)))
    (hD : horizontal F =O[atTop] (fun y : ℝ => Real.exp (-a*y))) (ρ : ℂ) :
    Differentiable ℂ (normalized F q ρ (MellinParitySelection.odd ε c)) ∧
    (∀ s : ℂ, normalized F q ρ (MellinParitySelection.odd ε c) (1-s)=
      c*normalized F q ρ (MellinParitySelection.odd ε c) s) ∧
    (∀ l r : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, l≤s.re → s.re≤r →
      ‖normalized F q ρ (MellinParitySelection.odd ε c) s‖≤C) ∧
    (c=-1 → normalized F q ρ (MellinParitySelection.odd ε c) (1/2)=0) := by
  have he0 : ε≠0 := by intro h; simp [h] at hε
  obtain ⟨_hint,hd,hfe,hb⟩ := SelfFrickeCompletion.completion he0 hs hi ha haxis hD
    (MellinParitySelection.odd ε c)
  have hsign : SelfFrickeCompletion.sign ε (MellinParitySelection.odd ε c)=c :=
    MellinParitySelection.sign ε c hε hc
  have hFE : ∀ s : ℂ, normalized F q ρ (MellinParitySelection.odd ε c) (1-s)=
      c*normalized F q ρ (MellinParitySelection.odd ε c) s := by
    intro s
    unfold normalized
    rw [hfe,hsign]
    ring
  refine ⟨GL2CompletionAdapter.differentiable_scale _ hd,hFE,
    GL2CompletionAdapter.strip_bound_scale _ hb,?_⟩
  intro hcneg
  apply MellinParitySelection.central_zero
  intro s
  simpa only [hcneg,neg_one_mul] using hFE s

/-- Actual vanishing of the geometric function forces BOTH raw Mellin profiles and completions to vanish. -/
lemma completed_zero (Q : ℝ) (δ : Bool) (s : ℂ) :
    MaassMellinCompletion.completed (SelfFrickeCompletion.profile (fun _ : ℍ => (0:ℂ)) δ) Q s=0 := by
  have hcoord : CompactQuotientGreen.coord (fun _ : ℍ => (0:ℂ))=(fun _ : ℂ => (0:ℂ)) := rfl
  cases δ <;> simp [SelfFrickeCompletion.profile,axis,oddAxis,horizontal,CompactEuclideanGreen.D,
    hcoord,MaassMellinCompletion.completed]

end DirichletWeylBound.SelectedFrickeCompletion
