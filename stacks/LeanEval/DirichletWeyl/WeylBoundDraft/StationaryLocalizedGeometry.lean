module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set
namespace DirichletWeylBound.StationaryLocalizedGeometry
open RescaledFourierProfile StationaryCorrectionProfile

/-- Every frequency window that meets the true stationary support has its center here. -/
def centerBox : Set (Fin 3 → ℝ) := Icc (fun _ => 1/16) (fun _ => 16)

/-- The complete image of the enlarged center box across the whole dyadic window. -/
def amplitudeBox : Set (Fin 3 → ℝ) := Icc (fun _ => 1/32) (fun _ => 32)

lemma center_of_support {b : Fin 3 → ℝ} {z : FourSpace} (hz : z∈FourierProfileGeometry.box)
    (hθ : StationaryFrequencyCutoff.theta (parameters b z)≠0) : b∈centerBox := by
  have hi (i : Fin 3) : 1/16≤b i ∧ b i≤16 := by
    have ha := StationaryFrequencyCutoff.theta_support hθ i
    change 1/8<b i*z i.castSucc ∧ b i*z i.castSucc<8 at ha
    have hz0 : 0<z i.castSucc := lt_of_lt_of_le (by norm_num) (hz i.castSucc).1
    have hb : 0<b i := (mul_pos_iff_of_pos_right hz0).mp (lt_trans (by norm_num) ha.1)
    constructor <;> nlinarith [(hz i.castSucc).1,(hz i.castSucc).2]
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

lemma parameters_mem {b : Fin 3 → ℝ} (hb : b∈centerBox) {z : FourSpace}
    (hz : z∈FourierProfileGeometry.box) : parameters b z∈amplitudeBox := by
  have hi (i : Fin 3) : 1/32≤parameters b z i ∧ parameters b z i≤32 := by
    constructor
    · calc
        (1/32 : ℝ) = (1/16)*(1/2) := by norm_num
        _ ≤ b i*z i.castSucc := mul_le_mul (hb.1 i) (hz i.castSucc).1 (by norm_num) (by linarith [hb.1 i])
    · exact (mul_le_mul (hb.2 i) (hz i.castSucc).2 (by linarith [(hz i.castSucc).1]) (by norm_num)).trans_eq (by norm_num)
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

lemma theta_parameters_mem {b : Fin 3 → ℝ} {z : FourSpace}
    (hθ : StationaryFrequencyCutoff.theta (parameters b z)≠0) :
    parameters b z∈TriplePhaseStationaryAmplitude.parameterBox :=
  StationaryFrequencyCutoff.support_theta hθ

lemma center_product {b : Fin 3 → ℝ} (hb : b∈centerBox) : b 0*b 1*b 2≤4096 := by
  have h0 : 0≤b 0 := by linarith [hb.1 0]
  have h1 : 0≤b 1 := by linarith [hb.1 1]
  have h2 : 0≤b 2 := by linarith [hb.1 2]
  calc
    _ ≤ (16 : ℝ)*16*16 := mul_le_mul (mul_le_mul (hb.2 0) (hb.2 1) h1 (by norm_num)) (hb.2 2) h2 (by norm_num)
    _ = _ := by norm_num

end DirichletWeylBound.StationaryLocalizedGeometry
