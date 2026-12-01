module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierProfileGeometry
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight RescaledFourierProfile
open scoped ContDiff Topology

def box : Set FourSpace := ProductMellin.box (fun _ => 1/2) (fun _ => 2)
def spatialBox : Set Space := ProductMellin.box (fun _ => 1/2) (fun _ => 2)
def parameterBox : Set Space := ProductMellin.box (fun _ => -1) (fun _ => 1)

lemma compact_box : IsCompact box := ProductMellin.isCompact_box _ _
lemma compact_spatialBox : IsCompact spatialBox := ProductMellin.isCompact_box _ _
lemma compact_parameterBox : IsCompact parameterBox := ProductMellin.isCompact_box _ _

def denominator (z : FourSpace) : ℝ := CoupledPoissonDomination.positiveClip (1/2) (z 3)
def reciprocal (z : FourSpace) : ℝ := (denominator z)⁻¹

lemma denominator_pos (z : FourSpace) : 0 < denominator z :=
  lt_of_lt_of_le (by norm_num) (CoupledPoissonDomination.positiveClip_lower (by norm_num) (z 3))

lemma contDiff_denominator : ContDiff ℝ ∞ denominator :=
  (CoupledPoissonDomination.contDiff_positiveClip (1/2)).comp (ProductMellin.contDiff_coordinate 3)

lemma contDiff_reciprocal : ContDiff ℝ ∞ reciprocal :=
  contDiff_denominator.inv (fun z => (denominator_pos z).ne')

lemma reciprocal_pos (z : FourSpace) : 0 < reciprocal z := inv_pos.mpr (denominator_pos z)

lemma denominator_eq {z : FourSpace} (hz : z ∈ box) : denominator z = z 3 :=
  CoupledPoissonDomination.positiveClip_eq (by norm_num) (hz 3).1

lemma reciprocal_mem {z : FourSpace} (hz : z ∈ box) : reciprocal z ∈ Icc (1/2 : ℝ) 2 := by
  rw [reciprocal,denominator_eq hz]
  have hp : 0 < z 3 := lt_of_lt_of_le (by norm_num) (hz 3).1
  rw [inv_eq_one_div]
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [(hz 3).2]
  · apply (div_le_iff₀ hp).mpr
    nlinarith [(hz 3).1]

/-- Uniform finite jets of a fixed jointly smooth coefficient family on compact parameter sets. -/
theorem exists_partial_bound {H A E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : H × A → E} (hF : ContDiff ℝ ∞ F) {K : Set H} {L : Set A}
    (hK : IsCompact K) (hL : IsCompact L) (N : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ N, ∀ y ∈ L, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (fun z => F (z,y)) x‖ ≤ D := by
  have hc : Continuous (fun p : H × A => ∑ i ∈ Finset.range (N+1),
      ‖iteratedFDeriv ℝ i (fun z => F (z,p.2)) p.1‖) :=
    continuous_finsetSum _ (fun i _ => (JointSmoothIntegral.contDiff_partial_jets hF i).continuous.norm)
  obtain ⟨C,hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro i hi y hy x hx
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ j (fun z => F (z,y)) x‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ j ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ j (fun z => F (z,y)) x‖| := le_abs_self _
    _ ≤ C := hC (x,y) ⟨hx,hy⟩
    _ ≤ _ := le_max_left _ _

def phaseFamily (w : Space × Space) (z : FourSpace) : ℝ :=
  ∑ i : Fin 3, w.1 i*((-2*Real.pi)*w.2 i*z i.castSucc*reciprocal z)

def phase (ν : Fin 3 → ℝ) (u : Space) (z : FourSpace) : ℝ :=
  ∑ i : Fin 3, ν i*((-2*Real.pi)*u i*z i.castSucc*reciprocal z)

def frequencySize (ν : Fin 3 → ℝ) : ℝ := 1+∑ i : Fin 3, |ν i|
def normalized (ν : Fin 3 → ℝ) : Space := WithLp.toLp 2 (fun i => ν i/frequencySize ν)

lemma frequencySize_ge_one (ν : Fin 3 → ℝ) : 1 ≤ frequencySize ν := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (ν i))
  dsimp [frequencySize]
  linarith

lemma normalized_mem (ν : Fin 3 → ℝ) : normalized ν ∈ parameterBox := by
  intro i
  have hR : 0 < frequencySize ν := lt_of_lt_of_le zero_lt_one (frequencySize_ge_one ν)
  have hi : |ν i| ≤ frequencySize ν := by
    have h := Finset.single_le_sum (fun j _ => abs_nonneg (ν j)) (Finset.mem_univ i)
    dsimp [frequencySize]
    linarith
  have hh : |ν i/frequencySize ν| ≤ 1 := by
    rw [abs_div,abs_of_pos hR]
    exact (div_le_one hR).mpr hi
  simpa only [normalized,mem_Icc] using abs_le.mp hh

lemma contDiff_phaseFamily : ContDiff ℝ ∞ (fun p : FourSpace × (Space × Space) => phaseFamily p.2 p.1) := by
  apply ContDiff.sum
  intro i _
  exact ((ProductMellin.contDiff_coordinate i).comp (contDiff_fst.comp contDiff_snd)).mul
    ((((contDiff_const.mul ((ProductMellin.contDiff_coordinate i).comp (contDiff_snd.comp contDiff_snd))).mul
      ((ProductMellin.contDiff_coordinate i.castSucc).comp contDiff_fst)).mul
        (contDiff_reciprocal.comp contDiff_fst)))

lemma phase_eq_normalized (ν : Fin 3 → ℝ) (u : Space) :
    phase ν u = fun z => frequencySize ν*phaseFamily (normalized ν,u) z := by
  funext z
  have hR : frequencySize ν ≠ 0 := (lt_of_lt_of_le zero_lt_one (frequencySize_ge_one ν)).ne'
  simp only [phase,phaseFamily,Finset.mul_sum,normalized]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

lemma contDiff_phase (ν : Fin 3 → ℝ) (u : Space) : ContDiff ℝ ∞ (phase ν u) := by
  rw [phase_eq_normalized]
  exact contDiff_const.mul (contDiff_phaseFamily.comp (contDiff_id.prodMk contDiff_const))

/-- All Fourier-phase jets retain the correct frequency degree. -/
theorem exists_phase_jet_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ν : Fin 3 → ℝ,
    ∀ u ∈ spatialBox, ∀ j ≤ N, ∀ z ∈ box,
      ‖iteratedFDeriv ℝ j (fun z => Complex.exp (I*(phase ν u z : ℂ))) z‖ ≤ C*(frequencySize ν)^j := by
  obtain ⟨D,hD,hb⟩ := exists_partial_bound contDiff_phaseFamily compact_box
    (compact_parameterBox.prod compact_spatialBox) N
  refine ⟨(N.factorial : ℝ)*D^N,by positivity,?_⟩
  intro ν u hu j hj z hz
  have hR : 1 ≤ frequencySize ν := frequencySize_ge_one ν
  have hh := FourierProfileCalculus.exp_jet_bound (contDiff_phase ν u) j z (D := D*frequencySize ν) (by
    intro i hi hij
    have hfc : ContDiff ℝ ∞ (phaseFamily (normalized ν,u)) :=
      contDiff_phaseFamily.comp (contDiff_id.prodMk contDiff_const)
    rw [phase_eq_normalized]
    rw [show (fun z => frequencySize ν*phaseFamily (normalized ν,u) z) =
      (fun z => frequencySize ν • phaseFamily (normalized ν,u) z) by rfl,
      iteratedFDeriv_const_smul_apply' (hfc.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le zero_lt_one hR)]
    calc
      _ ≤ frequencySize ν*D := mul_le_mul_of_nonneg_left (hb i (hij.trans hj) _ ⟨normalized_mem ν,hu⟩ z hz) (by linarith)
      _ = (D*frequencySize ν)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith) hi)
  apply hh.trans
  calc
    _ = (j.factorial : ℝ)*D^j*(frequencySize ν)^j := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.FourierProfileGeometry
