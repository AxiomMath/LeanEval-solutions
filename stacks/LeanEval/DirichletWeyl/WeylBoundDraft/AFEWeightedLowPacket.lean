module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaWeightJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSpectralPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestCommonSeedBesselIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowPacket
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ContDiff ComplexConjugate

/-- The genuine AFE weight is uniformly bounded on the real spectral axis. -/
lemma weight_bound (j : ℕ) (hj : 1≤j) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) (χ : DirichletCharacter ℂ q) (t x : ℝ),0<x →
      ‖GL2AFEWeight.weight χ j t x‖≤C := by
  obtain ⟨C,hC,hb⟩ := GL2AFEWeightResidue.exists_weight_full_decay j hj 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q χ t x hx
  apply (hb q χ t x hx).trans
  calc
    _ ≤ C*1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)) hC.le
    _ = C := mul_one C

lemma weight_smooth {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) : ContDiff ℝ ∞ (fun t : ℝ => GL2AFEWeight.weight χ j t x) := by
  simpa only [iteratedDeriv_zero] using GL2GammaDerivative.contDiff_mixed_weight χ j hj 0 hx

/-- AFE dependence remains inside the spectral packet. -/
def packet {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x t : ℝ) : ℂ :=
  LowTestSquareRootPacket.packet T (t:ℂ)*GL2AFEWeight.weight χ j t x

lemma even {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) :
    Function.Even (packet T χ j x) := by
  intro t
  simp only [packet,ofReal_neg,LowTestSquareRootPacket.even,GL2AFEWeight.weight_neg]

lemma smooth {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) : ContDiff ℝ ∞ (packet T χ j x) :=
  (LowTestSquareRootPacket.smooth_real T).mul (weight_smooth χ j hj hx)

lemma continuous {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) : Continuous (packet T χ j x) := (smooth T χ j hj hx).continuous

lemma low_conj (T t : ℝ) : conj (LowTestSquareRootPacket.packet T (t:ℂ))=
    LowTestSquareRootPacket.packet T (t:ℂ) := by
  simp [LowTestSquareRootPacket.packet,LowTestHolomorphicRoot.real_eq_sqrt,
    map_div₀,map_mul,map_ofNat,←Complex.exp_conj]

lemma conj_packet {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ)
    {x : ℝ} (hx : 0<x) (t : ℝ) : conj (packet T χ j x t)=packet T χ j x t := by
  rw [packet,map_mul,low_conj,GL2AFEWeight.weight_conj χ j t hx]

/-- Actual spectral L2 for the original KL measure, uniformly bounded AFE multiplier. -/
lemma memLp {q : ℕ} {T : ℝ} (hT : 1≤T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) :
    MemLp (fun t : Positive => packet T χ j x t) 2 spectral := by
  obtain ⟨C,hC,hb⟩ := weight_bound j hj
  apply ((LowTestSpectralPacket.memLp hT).norm.const_mul C).mono'
    ((continuous T χ j hj hx).comp continuous_subtype_val).aestronglyMeasurable
  filter_upwards [] with t
  change ‖packet T χ j x t‖≤C*‖LowTestSquareRootPacket.packet T ((t:ℝ):ℂ)‖
  rw [packet,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb q χ t x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The exact mixed multiplier, including the conjugation on the second seed. -/
lemma product {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {x y : ℝ} (hy : 0<y) (t : ℝ) :
    packet T χ j x t*conj (packet T χ k y t)=
      (SpectralTest.lowTest T (t:ℂ)*GL2AFEWeight.weight χ j t x*
        GL2AFEWeight.weight χ k t y)/(Real.cosh (Real.pi*t):ℂ) := by
  rw [packet,packet,map_mul,GL2AFEWeight.weight_conj χ k t hy]
  calc
    _ = (LowTestSquareRootPacket.packet T (t:ℂ)*conj (LowTestSquareRootPacket.packet T (t:ℂ)))*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y := by ring
    _ = _ := by rw [LowTestCommonSeedBesselIdentity.packet_product];ring

end DirichletWeylBound.AFEWeightedLowPacket
