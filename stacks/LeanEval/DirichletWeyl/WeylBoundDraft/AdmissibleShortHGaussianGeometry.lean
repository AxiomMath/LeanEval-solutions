module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplementIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianOriginal
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHGaussianGeometry
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open TriplePhaseStationaryDyadic AdmissibleShortSpatialComplementIdentity

def frequency (e : Signs)(x : Space 4) : Fin 3→ℝ := fun i=>HActualMellin.realSigns e i*x i.castSucc

def height (q : ℕ)(n : DyadicSeries.Scale)(x : Space 4) : ℝ := heightScale n/((q:ℝ)*x 3)

def parameters (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(x : Space 4) : Fin 3→ℝ :=
  frequencyParameters σ n (frequency e x)

lemma height_pos (q : ℕ)[NeZero q](n : DyadicSeries.Scale){x : Space 4}(hx : x∈positive) :
    0<height q n x := div_pos (heightScale_pos n) (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (hx 3))

lemma scaled_frequency {σ : ℝ}(hσ : σ^2=1)(q : ℕ)[NeZero q](n : DyadicSeries.Scale)
    (e : Signs){x : Space 4}(hx : x∈positive) :
    (fun i=>σ*height q n x*parameters σ n e x i)=
      (fun i=>frequency e x i*DyadicPoisson.scales n i/((q:ℝ)*x 3)) := by
  funext i
  unfold height parameters frequencyParameters
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  field_simp [hq,(hx 3).ne',(heightScale_pos n).ne']
  rw [hσ,one_mul]

/-- The literal arithmetic cubic phase cancels exactly the spatial cubic factor. -/
lemma phase_eq {σ : ℝ}(hσ : σ^2=1)(q : ℕ)(n : DyadicSeries.Scale)(e : Signs)(x : Space 4) :
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign false e) x=
      (TriplePhaseStationaryIntegral.cubicFactor σ (height q n x) (parameters σ n e x))⁻¹ := by
  rw [height,parameters,TriplePhaseStationaryPhysical.cubicFactor_eq hσ,←Complex.exp_neg]
  unfold JointModulusMellin.cubicPhase AdmissibleShortHProfile.phaseSign HActualMellin.phaseSign frequency
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  push_cast
  ring

lemma retained_two_packets {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ σ X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hσ : σ^2=1)(hX : 0<X)
    (a : Fin 3→ℝ)(v : ℝ) :
    (TriplePhaseStationaryIntegral.cubicFactor σ X a)⁻¹*
      retained χ T Δ Y₁ Y₂ σ X (fun i=>σ*X*a i) v=
      CoshResidualPhase.factor (X*σ*(a 0*a 1*a 2)) v*
        (ShortPacketIdentity.centerPhase (-1) T v*
          AdmissibleShortGaussianPhysical.physical χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ X a v+
         ShortPacketIdentity.centerPhase (-1) (-T) v*
          AdmissibleShortGaussianPhysical.physical χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ X a v) := by
  rw [retained,cutoff,AdmissibleShortSpatialComplement.moving_parameters,parameters_scaled hσ hX]
  have h := AdmissibleShortGaussianOriginal.actual_compensated_two_packets χ hΔ hDT hY₁ hY₂ hX σ v a
  unfold AdmissibleShortGaussianPhysical.physical
  convert h using 1
  ring

/-- Exact original retained PLUS integrand in physical H coordinates, with both T carriers. -/
lemma actual_retained {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hσ : σ^2=1)
    (n : DyadicSeries.Scale)(e : Signs){x : Space 4}(hx : x∈positive)(v : ℝ) :
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign false e) x*
      retained χ T Δ Y₁ Y₂ σ (height q n x)
        (fun i=>frequency e x i*DyadicPoisson.scales n i/((q:ℝ)*x 3)) v=
      CoshResidualPhase.factor (height q n x*σ*(parameters σ n e x 0*parameters σ n e x 1*parameters σ n e x 2)) v*
        (ShortPacketIdentity.centerPhase (-1) T v*
          AdmissibleShortGaussianPhysical.physical χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ (height q n x) (parameters σ n e x) v+
         ShortPacketIdentity.centerPhase (-1) (-T) v*
          AdmissibleShortGaussianPhysical.physical χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ (height q n x) (parameters σ n e x) v) := by
  rw [phase_eq hσ,←scaled_frequency hσ q n e hx]
  exact retained_two_packets χ hΔ hDT hY₁ hY₂ hσ (height_pos q n hx) _ v

end DirichletWeylBound.AdmissibleShortHGaussianGeometry
