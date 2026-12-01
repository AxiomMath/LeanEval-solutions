module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellGaussian
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianOriginal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhShellIdentity
open AdmissibleShortSinhShellGaussian

/-- Six genuinely independent shell coordinates. -/
def point (r w : ℝ)(a : Fin 3→ℝ)(W : ℝ) : Param := WithLp.toLp 2 ![r,w,a 0,a 1,a 2,W]

def lifted (r w : ℝ)(a : Fin 3→ℝ) : Fin 3→ℝ :=
  SinhShellGeometry.parameters ((r,w),((a,0),0))

lemma coordinates_point (r w : ℝ)(a : Fin 3→ℝ)(W : ℝ)(z : TriplePhaseGeometry.Vector) :
    coordinates (point r w a W,z)=((r,w),((a,z),W)) := by
  have ha : (fun i : Fin 3=>point r w a W ⟨i.val+2,by omega⟩)=a := by
    funext i
    fin_cases i <;> rfl
  change ((r,w),((fun i : Fin 3=>point r w a W ⟨i.val+2,by omega⟩),z),W)=_
  rw [ha]

lemma moving_lifted {r w : ℝ}(hr : r≠0)(hw : 1/2≤w)(a : Fin 3→ℝ) :
    AdmissibleShortResidualPhase.moving (lifted r w a) (r*w)=
      AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w) := by
  have h := SinhShellGeometry.moving_eq (p:=((r,w),((a,0),0))) hr hw
  simpa only [SinhShellGeometry.physical,SinhShellGeometry.shell_eq (p:=((r,w),((a,0),0))) hw,lifted] using h

/-- Exact connection of the new nonsingular shell family with the original Gaussian packet. -/
lemma packet_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r w W : ℝ)
    (a : Fin 3→ℝ)(hw : 1/2≤w) :
    packet χ j l m σ s T Δ b Y₁ Y₂ u (point r w a W)=
      AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂ u
        (AdmissibleShortGaussianParameters.parameters (r*w) (lifted r w a) W) := by
  unfold packet AdmissibleShortGaussianBound.packet TriplePhaseParameterJets.family
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1
  unfold amplitude AdmissibleShortSinhShellPacket.packetJet AdmissibleShortGaussianAmplitude.amplitude
  rw [coordinates_point,AdmissibleShortGaussianParameters.coordinates_parameters]
  congr 1
  change (SinhShellGeometry.physical ((r,w),((a,z),W)),
    ((SinhShellGeometry.parameters ((r,w),((a,z),W)),z),W))=(r*w,((lifted r w a,z),W))
  rw [SinhShellGeometry.physical,SinhShellGeometry.shell_eq hw]
  rfl

/-- Both original corrected carriers are retained in the actual sinh stationary normal form.
The shell radius can tend to zero while the independent shell coordinate remains at least 1/2. -/
theorem compensated_two_packets {q : ℕ}(χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ X r w : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)
    (hX : 0<X)(hr : 0<r)(hw : 1/2≤w)(σ : ℝ)(a : Fin 3→ℝ) :
    (StationaryFrequencyCutoff.theta (AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w)):ℂ)*
      (TriplePhaseStationaryIntegral.cubicFactor σ X (fun i=>r*a i)*
        TriplePhaseIntegral.integral σ (X*Real.sinh (r*w)) 1 (fun i=>σ*X*(r*a i))
          (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ (r*w)))=
      SinhResidualPhase.factor (X*σ*((r*a 0)*(r*a 1)*(r*a 2))) (r*w)*
        (ShortPacketIdentity.centerPhase (-1) T (r*w)*
          packet χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ (Real.log (X*Real.sinh (r*w))) (point r w a (Δ*(r*w)))+
        ShortPacketIdentity.centerPhase (-1) (-T) (r*w)*
          packet χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ (Real.log (X*Real.sinh (r*w))) (point r w a (Δ*(r*w)))) := by
  have hv : 0<r*w := mul_pos hr (by linarith)
  have he := AdmissibleShortGaussianIdentity.localized_integral_two_packets χ hΔ hDT hY₁ hY₂
    σ (Real.log (X*Real.sinh (r*w))) (r*w) (lifted r w a)
  rw [AdmissibleShortGaussianOriginal.localized_integral_eq χ hΔ hDT hY₁ hY₂,
    moving_lifted hr.ne' hw a] at he
  rw [AdmissibleShortSinhResidualPhase.actual_compensated χ T Δ Y₁ Y₂ σ hX hv,
    packet_eq χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ _ r w _ a hw,
    packet_eq χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ _ r w _ a hw,←he]
  ring

end DirichletWeylBound.AdmissibleShortSinhShellIdentity
