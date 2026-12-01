module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHGaussianGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadLogCutoffFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHGaussianNormalized
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianGeometry

def base (L : Fin 4→ℝ) : Space 4 := WithLp.toLp 2 L

def center (q : ℕ)(n : DyadicSeries.Scale)(L : Fin 4→ℝ) : ℝ := height q n (base L)

def stationary (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ) : Fin 3→ℝ :=
  parameters σ n e (base L)

lemma point_positive (L : Fin 4→ℝ)(hL : ∀i,0<L i)(z : Space 4) :
    BroadLogCutoffFamily.point L z∈positive := fun i=>mul_pos (hL i) (Real.exp_pos _)

lemma center_pos (q : ℕ)[NeZero q](n : DyadicSeries.Scale)(L : Fin 4→ℝ)(hL : ∀i,0<L i) :
    0<center q n L := AdmissibleShortHGaussianGeometry.height_pos q n hL

lemma height_point (q : ℕ)(n : DyadicSeries.Scale)(L : Fin 4→ℝ)(z : Space 4) :
    height q n (BroadLogCutoffFamily.point L z)=center q n L/(expPoint z 3) := by
  simp only [center,height,base,BroadLogCutoffFamily.point,expPoint]
  ring

lemma parameters_point (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(z : Space 4) :
    parameters σ n e (BroadLogCutoffFamily.point L z)=
      (fun i=>stationary σ n e L i*expPoint z i.castSucc) := by
  funext i
  simp only [stationary,parameters,base,BroadLogCutoffFamily.point,AdmissibleShortHGaussianGeometry.frequency,TriplePhaseStationaryDyadic.frequencyParameters,expPoint]
  ring

lemma physical_point {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(n : DyadicSeries.Scale)
    (e : Signs)(L : Fin 4→ℝ)(hL : ∀i,0<L i)(σ s T Δ b Y₁ Y₂ v : ℝ)(z : Space 4) :
    AdmissibleShortGaussianPhysical.physical χ 0 0 0 σ s T Δ b Y₁ Y₂
      (height q n (BroadLogCutoffFamily.point L z)) (parameters σ n e (BroadLogCutoffFamily.point L z)) v=
    AdmissibleShortFullLogGaussianPhysical.physical χ 0 0 0 σ s T Δ b
      (AdmissibleShortTransverseGeometry.coordinates (Real.log (center q n L)) (Real.log Y₁) (Real.log Y₂)
        (stationary σ n e L) (z,v)) := by
  rw [height_point,parameters_point]
  exact (AdmissibleShortTransverseGeometry.physical_eq χ 0 0 0 σ s T Δ b Y₁ Y₂ v (center_pos q n L hL) _ z).symm

lemma residual_point (q : ℕ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(σ : ℝ)(z : Space 4) :
    height q n (BroadLogCutoffFamily.point L z)*σ*
      (parameters σ n e (BroadLogCutoffFamily.point L z) 0*parameters σ n e (BroadLogCutoffFamily.point L z) 1*
        parameters σ n e (BroadLogCutoffFamily.point L z) 2)=
      (center q n L*σ*(stationary σ n e L 0*stationary σ n e L 1*stationary σ n e L 2))*
        CubicPhaseMellin.ratio (expPoint z) := by
  rw [height_point,parameters_point]
  change center q n L/(expPoint z 3)*σ*
    ((stationary σ n e L 0*expPoint z 0)*(stationary σ n e L 1*expPoint z 1)*(stationary σ n e L 2*expPoint z 2))=_
  unfold CubicPhaseMellin.ratio
  ring

lemma normalization_point {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)
    (L : Fin 4→ℝ)(hL : ∀i,0<L i)(z : Space 4) :
    AdmissibleShortHProfile.normalization χ b (BroadLogCutoffFamily.point L z)=
      AdmissibleShortHProfile.normalization χ b (base L)*(Real.exp (2*z 3):ℂ) := by
  unfold AdmissibleShortHProfile.normalization BroadLogCutoffFamily.point base
  dsimp only
  rw [two_mul,Real.exp_add,Real.exp_neg]
  push_cast
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hL3 : (L 3:ℂ)≠0 := by exact_mod_cast (hL 3).ne'
  have he : (Real.exp (z 3):ℂ)≠0 := by exact_mod_cast Real.exp_ne_zero (z 3)
  field_simp

end DirichletWeylBound.AdmissibleShortHGaussianNormalized
