module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortJointFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHProfile
open Complex MeasureTheory Set ProductMellin HOctantPoisson
open scoped ContDiff FourierTransform
abbrev Space := ProductMellin.Space 4

def twist (q : ℕ)(b : Bool)(e : Signs) : (ZMod q)ˣ := if b then -(signProduct q e) else signProduct q e

def phaseSign (b : Bool)(e : Signs) : ℝ := if b then -HActualMellin.phaseSign e else HActualMellin.phaseSign e

/-- Both original sign constants and the reciprocal square modulus belong to the literal profile. -/
def normalization {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(x : Space) : ℂ :=
  AdmissibleShortHArithmetic.multiplier χ b/((q:ℂ)*(((q:ℝ)*x 3:ℝ):ℂ)^2)

def weight {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs)(ψ : Space→ℝ)(x : Space) : ℂ :=
  (ψ x:ℂ)*(normalization χ b x*(JointModulusMellin.cubicPhase q (phaseSign b e) x*
    AdmissibleShortJointFourier.four χ b T Δ d n (HActualMellin.realSigns e) x))

lemma contDiffOn_normalization {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool) :
    ContDiffOn ℝ ∞ (normalization χ b) (positive (d:=4)) := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hd : ContDiffOn ℝ ∞ (fun x : Space => (q:ℝ)*((q:ℝ)*x 3)^2) positive :=
    contDiffOn_const.mul ((contDiffOn_const.mul (contDiff_coordinate 3).contDiffOn).pow 2)
  have hn : ∀x ∈ positive (d:=4), (q:ℝ)*((q:ℝ)*x 3)^2≠0 := by
    intro x hx
    exact (mul_pos hq (sq_pos_of_pos (mul_pos hq (hx 3)))).ne'
  have hh := (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Space => AdmissibleShortHArithmetic.multiplier χ b) positive).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hd.inv hn))
  refine hh.congr (fun x _ => ?_)
  change AdmissibleShortHArithmetic.multiplier χ b / _ =
    AdmissibleShortHArithmetic.multiplier χ b * (((q:ℝ)*((q:ℝ)*x 3)^2)⁻¹:ℝ)
  simp only [div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]

lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(e : Signs)
    {ψ : Space→ℝ}(hψ : ContDiff ℝ ∞ ψ){a z : Fin 4→ℝ}(ha : ∀i,0<a i)
    (hs : Function.support ψ⊆box a z) : ContDiff ℝ ∞ (weight χ b T Δ d n e ψ) := by
  unfold weight
  exact JointModulusMellin.contDiff_cutoff_mul hψ ha hs
    ((contDiffOn_normalization χ b).mul ((JointModulusMellin.contDiffOn_cubicPhase _).mul
      (AdmissibleShortJointFourier.contDiffOn_four χ b T hΔ hd n _)))

lemma support_subset {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs)(ψ : Space→ℝ) : Function.support (weight χ b T Δ d n e ψ)⊆Function.support ψ := by
  intro x hx he
  exact hx (by simp [weight,he])

lemma compact {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs){ψ : Space→ℝ}(hψ : HasCompactSupport ψ) : HasCompactSupport (weight χ b T Δ d n e ψ) :=
  hψ.mono (support_subset χ b T Δ d n e ψ)

def sampled {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs)(ψ : Space→ℝ)(v : GlobalHSeries.Index) : ℂ :=
  letI : NeZero v.2.2.val := ⟨v.2.2.ne_zero⟩
  (ψ (HSeriesMellin.point v):ℂ)*AdmissibleShortDyadicPoisson.term (r:=v.2.2.val) χ T Δ d n b
    (octant e (HActualMellin.frequency v))

lemma coefficient_point {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(e : Signs)(v : GlobalHSeries.Index) :
    AdmissibleShortHArithmetic.coefficient χ b (octant e (HActualMellin.frequency v)) v.2.2.val=
      HSeriesMellin.coefficient χ (twist q b e) v := by
  have he : ((octant e (HActualMellin.frequency v)) 0).natAbs=v.1.1.val := natAbs_signed _ _
  cases b
  · simp only [AdmissibleShortHArithmetic.coefficient,Bool.false_eq_true,ite_false,he,H_octant,
      HSeriesMellin.coefficient,twist]
    rfl
  · simp only [AdmissibleShortHArithmetic.coefficient,ite_true,he,H_minus_octant,
      HSeriesMellin.coefficient,twist]
    rfl

lemma phase_point {q : ℕ}[NeZero q](b : Bool)(e : Signs)(v : GlobalHSeries.Index) :
    letI : NeZero v.2.2.val := ⟨v.2.2.ne_zero⟩
    AdmissibleShortHArithmetic.phase (q:=q) (r:=v.2.2.val) b (octant e (HActualMellin.frequency v))=
      JointModulusMellin.cubicPhase q (phaseSign b e) (HSeriesMellin.point v) := by
  let : NeZero v.2.2.val := ⟨v.2.2.ne_zero⟩
  cases b
  · have h := HActualMellin.cubicPhase_point q 1 e v
    rw [one_mul,SignedPoissonMellin.phase_plus_point] at h
    exact h.symm
  · have h := HActualMellin.cubicPhase_point q (-1) e v
    rw [neg_one_mul,SignedPoissonMellin.phase_minus_point] at h
    exact h.symm

/-- Exact sampled NEWshort identification with the actual weighted H series, not a decomposition hypothesis. -/
theorem sampled_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(e : Signs)(ψ : Space→ℝ)(v : GlobalHSeries.Index) :
    sampled χ b T Δ d n e ψ v=HSeriesMellin.weightedTerm χ (twist q b e) (weight χ b T Δ d n e ψ) v := by
  let : NeZero v.2.2.val := ⟨v.2.2.ne_zero⟩
  simp only [sampled,AdmissibleShortHArithmetic.term_eq_H χ hχ,coefficient_point,phase_point,
    HSeriesMellin.weightedTerm,weight,normalization,AdmissibleShortJointFourier.four]
  rw [HActualMellin.modulus_point,HActualMellin.signedFrequency_point]
  push_cast
  ring

end DirichletWeylBound.AdmissibleShortHProfile
