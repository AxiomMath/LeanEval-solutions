module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogMellinConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhMellin
open AdmissibleShortPacketEnvelope

lemma carrier_factor (b y v : ℝ) :
    Complex.exp ((SinhResidualPhase.phase (-b) y v:ℂ)*I)=
      ShortPacketIdentity.centerPhase (-1) b v*
        Complex.exp (I*((y*Real.log (SinhResidualPhase.shape v):ℝ):ℂ)) := by
  unfold SinhResidualPhase.phase ShortPacketIdentity.centerPhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Actual corrected AFE packet gains R/sqrt(|y|) against the MINUS residual Mellin phase. -/
theorem exists_bound (l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ b y₁ y₂ y R u v : ℝ),
      1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → y≠0 → 0<R → R≤1 → u<v →
      (∀w∈uIcc u v,w≠0 ∧ |w|≤R) →
      ‖∫w in u..v,Complex.exp ((SinhResidualPhase.phase (-b) y w:ℂ)*I)*
        normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w‖≤C*R/Real.sqrt |y| := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortLogMellinConsumer.exists_bound l m
  refine ⟨C,hC,?_⟩
  intro q χ T Δ b y₁ y₂ y R u v hΔ hDT hbt hy₁ hy₂ hy hR hR1 huv hw
  simpa only [SinhResidualPhase.phase_eq,abs_neg] using
    hb χ T Δ b y₁ y₂ (-y) R u v hΔ hDT hbt hy₁ hy₂ (neg_ne_zero.mpr hy) hR hR1 huv hw

/-- Operator-valued transverse derivatives have the same genuine MINUS curvature gain. -/
theorem vector_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ E] {a : ℝ→E} {b y R M V u v : ℝ}
    (hy : y≠0) (hR : 0<R) (hR1 : R≤1) (huv : u<v)
    (hsupport : ∀w∈uIcc u v,w≠0 ∧ |w|≤R)
    (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a))
    (hM : 0≤M) (hb : ∀w,‖a w‖≤M) (hV : 0≤V) (hv : (∫w : ℝ,‖deriv a w‖)≤V) :
    ‖∫w in u..v,Complex.exp ((SinhResidualPhase.phase b y w:ℂ)*I) • a w‖≤
      8*Real.cosh 1*(M+V)*R/Real.sqrt |y| := by
  simpa only [SinhResidualPhase.phase_eq,abs_neg] using
    VectorCoshLogMellin.sqrt_bound (T:=b) (neg_ne_zero.mpr hy) hR hR1 huv hsupport ha hi hM hb hV hv

end DirichletWeylBound.AdmissibleShortSinhMellin
