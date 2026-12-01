module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedTestForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspComplexLogPackets
open Complex MeasureTheory CompactQuotientL2 AllCuspLogPackets WeightedGradientL2 EffectiveNebentypus
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Arbitrary actual complex smooth compact logarithmic tests. -/
abbrev Test := {g : ℝ → ℂ // ContDiff ℝ ∞ g ∧ HasCompactSupport g}

def realPart (g : Test) : CompactLogCuspTests.Test :=
  ⟨fun r => (g.val r).re, Complex.reCLM.contDiff.comp g.property.1,
    g.property.2.comp_left (show Complex.re 0=0 from rfl)⟩

def imagPart (g : Test) : CompactLogCuspTests.Test :=
  ⟨fun r => (g.val r).im, Complex.imCLM.contDiff.comp g.property.1,
    g.property.2.comp_left (show Complex.im 0=0 from rfl)⟩

def ofReal (g : CompactLogCuspTests.Test) : Test :=
  ⟨fun r => (g.val r:ℂ), Complex.ofRealCLM.contDiff.comp g.property.1,
    g.property.2.comp_left (show ((0:ℝ):ℂ)=0 from rfl)⟩

/-- The explicit compact complex seed is the real seed plus I times the imaginary seed. -/
def seed (i : SingularCusp χ) (g : Test) : SmoothSeed :=
  AllCuspLogPackets.seed χ i (realPart g) + I • AllCuspLogPackets.seed χ i (imagPart g)

/-- A genuine original full-group Poincare vector for every complex compact logarithmic test. -/
def packet (i : SingularCusp χ) (g : Test) : DomainL2 q :=
  WeightedGradientL2.value (character χ) (norm_character χ) (seed χ i g)

lemma packet_parts (i : SingularCusp χ) (g : Test) : packet χ i g =
    AllCuspLogPackets.packet χ i (realPart g) + I • AllCuspLogPackets.packet χ i (imagPart g) := by
  unfold packet seed
  rw [WeightedTestForm.value_add, WeightedTestForm.value_smul]
  rfl

lemma integrable_pair (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    Integrable (fun r => g.val r * AllCuspLogPairing.logMean χ F i r) := by
  have h := (AllCuspLogPairing.integrable_pair χ F i (realPart g)).add
    ((AllCuspLogPairing.integrable_pair χ F i (imagPart g)).const_mul I)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [realPart, imagPart, Complex.real_smul, Pi.add_apply]
  rw [← mul_assoc, mul_comm I ((g.val r).im:ℂ), ← add_mul, Complex.re_add_im]

/-- Exact complex logarithmic unfolding for the original all-cusp Poincare family. -/
theorem inner_packet (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    inner ℂ F (packet χ i g)=∫ r, g.val r * AllCuspLogPairing.logMean χ F i r := by
  rw [packet_parts, inner_add_right, inner_smul_right,
    AllCuspLogPairing.inner_packet, AllCuspLogPairing.inner_packet, ← integral_const_mul,
    ← integral_add (AllCuspLogPairing.integrable_pair χ F i (realPart g))
      ((AllCuspLogPairing.integrable_pair χ F i (imagPart g)).const_mul I)]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [realPart, imagPart, Complex.real_smul, Pi.add_apply]
  rw [← mul_assoc, mul_comm I ((g.val r).im:ℂ), ← add_mul, Complex.re_add_im]

lemma packet_ofReal (i : SingularCusp χ) (g : CompactLogCuspTests.Test) :
    packet χ i (ofReal g)=AllCuspLogPackets.packet χ i g := by
  apply ext_inner_left ℂ
  intro F
  rw [inner_packet, AllCuspLogPairing.inner_packet]
  rfl

/-- Every actual complex compact-log packet at the genuine finite singular atlas. -/
def packets : Set (DomainL2 q) := {v | ∃ i : SingularCusp χ, ∃ g : Test, v=packet χ i g}

theorem annihilator_iff (F : DomainL2 q) :
    (∀ v ∈ packets χ, inner ℂ F v=0) ↔ F ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  constructor
  · intro h
    apply (AllCuspLogDensity.annihilator_iff χ F).mp
    rintro v ⟨i,g,rfl⟩
    rw [← packet_ofReal χ i g]
    exact h _ ⟨i,ofReal g,rfl⟩
  · intro h
    have hr := (AllCuspLogDensity.annihilator_iff χ F).mpr h
    rintro v ⟨i,g,rfl⟩
    rw [packet_parts, inner_add_right, inner_smul_right, hr _ ⟨i,realPart g,rfl⟩,
      hr _ ⟨i,imagPart g,rfl⟩, mul_zero, add_zero]

theorem closure_span : (Submodule.span ℂ (packets χ)).topologicalClosure =
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ :=
  ClosedSpanAnnihilator.closure_eq_orthogonal (packets χ)
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule (annihilator_iff χ)

end DirichletWeylBound.AllCuspComplexLogPackets
