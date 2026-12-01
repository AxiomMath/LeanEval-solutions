module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelfFrickeProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinCompletion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelfFrickeCompletion
open Complex UpperHalfPlane MeasureTheory Set Filter Asymptotics
open CompactQuotientGreen SelfFrickeProfiles
open scoped Topology ContDiff

/-- Select the actual axis or y-scaled horizontal derivative profile. -/
def profile (F : ℍ → ℂ) (δ : Bool) : ℝ → ℂ := if δ then oddAxis F else axis F

def sign (ε : ℂ) (δ : Bool) : ℂ := if δ then -ε else ε

/-- Generic analytic adapter, explicitly conditional on a genuine self-Fricke identity and decay.
The original finite-Gauss-twist consumer supplies all these premises. -/
theorem completion {q : ℕ} [NeZero q] {F : ℍ → ℂ} {ε : ℂ} (hε : ε≠0)
    (hs : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hi : ∀ z, F (FrickeMatrix.W (q*q) • z)=ε*F z)
    {c : ℝ} (hc : 0<c)
    (haxis : axis F =O[atTop] (fun y : ℝ => Real.exp (-c*y)))
    (hD : horizontal F =O[atTop] (fun y : ℝ => Real.exp (-c*y))) (δ : Bool) :
    (∀ s : ℂ, IntegrableOn (fun y : ℝ => profile F δ y*(y:ℂ)^(s-3/2)) (Ioi 0)) ∧
    Differentiable ℂ (MaassMellinCompletion.completed (profile F δ) q) ∧
    (∀ s : ℂ, MaassMellinCompletion.completed (profile F δ) q (1-s)=
      sign ε δ*MaassMellinCompletion.completed (profile F δ) q s) ∧
    (∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b →
      ‖MaassMellinCompletion.completed (profile F δ) q s‖≤C) := by
  have hcont : ContinuousOn (profile F δ) (Ioi 0) := by
    cases δ
    · exact continuous_axis (continuous_of_coord hs.continuousOn)
    · exact continuous_oddAxis hs
  have hd : ∀ r : ℝ, profile F δ =O[atTop] (fun y : ℝ => y^r) := by
    cases δ
    · exact MaassMellinProfile.rapid_of_exp hc haxis
    · exact rapid_oddAxis hc hD
  have hinv : ∀ y : ℝ, 0<y → profile F δ (1/((q:ℝ)^2*y))=sign ε δ*profile F δ y := by
    cases δ
    · exact fun y hy => axis_inversion hi hy
    · exact fun y hy => oddAxis_inversion hs hi hy
  have hsign : sign ε δ≠0 := by cases δ <;> simpa only [sign,Bool.false_eq_true,↓reduceIte,neg_ne_zero] using hε
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact ⟨MaassMellinCompletion.integrable hq hsign hcont hd hinv,
    MaassMellinCompletion.differentiable hq hsign hcont hd hinv,
    MaassMellinCompletion.functional_equation hq hsign hcont hd hinv,
    MaassMellinCompletion.exists_strip_bound hq hsign hcont hd hinv⟩

end DirichletWeylBound.SelfFrickeCompletion
