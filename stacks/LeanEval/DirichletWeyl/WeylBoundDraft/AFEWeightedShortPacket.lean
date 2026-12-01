module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCommonSeedBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ExtendedHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortPacket
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

/-- The actual NEWshort spectral root with its genuine spectral AFE multiplier. -/
def packet {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x t : ℝ) : ℂ :=
  AdmissibleShortRoot.root T Δ (t:ℂ)*GL2AFEWeight.weight χ j t x

/-- The original Re2 Mellin weight gives the complex extension of the same packet. -/
def complexPacket {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  AdmissibleShortRoot.root T Δ z*GL2ComplexWeight.weight χ j z x

lemma complexPacket_real {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x t : ℝ) :
    complexPacket T Δ χ j x (t:ℂ)=packet T Δ χ j x t := by
  rw [complexPacket,GL2ComplexWeight.weight_real,packet]

lemma even {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) :
    Function.Even (packet T Δ χ j x) := by
  intro t
  simp only [packet,ofReal_neg,AdmissibleShortRoot.even,GL2AFEWeight.weight_neg]

lemma complex_even {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) (z : ℂ) :
    complexPacket T Δ χ j x (-z)=complexPacket T Δ χ j x z := by
  simp only [complexPacket,AdmissibleShortRoot.even,GL2ComplexWeight.weight_neg]

lemma continuous {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) : Continuous (packet T Δ χ j x) :=
  (AdmissibleShortRoot.continuous_real T Δ).mul (AFEWeightedLowPacket.weight_smooth χ j hj hx).continuous

lemma conj_packet {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ)
    {x : ℝ} (hx : 0<x) (t : ℝ) : conj (packet T Δ χ j x t)=packet T Δ χ j x t := by
  have hr : conj (AdmissibleShortRoot.root T Δ (t:ℂ))=AdmissibleShortRoot.root T Δ (t:ℂ) := by
    rw [AdmissibleShortRoot.real_eq]
    exact conj_ofReal _
  rw [packet,map_mul,hr,GL2AFEWeight.weight_conj χ j t hx]

/-- Every polynomially weighted spectral L2 norm remains finite for the actual AFE multiplier. -/
lemma memLp_polynomial {q : ℕ} {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) (n : ℕ) :
    MemLp (fun t : Positive => (1+|(t:ℝ)|)^n*‖packet T Δ χ j x t‖) 2 spectral := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowPacket.weight_bound j hj
  have hc : Continuous (fun t : Positive => (1+|(t:ℝ)|)^n*‖packet T Δ χ j x t‖) :=
    (by fun_prop : Continuous (fun t : Positive => (1+|(t:ℝ)|)^n)).mul
      ((continuous T Δ χ j hj hx).comp continuous_subtype_val).norm
  apply ((AdmissibleShortSmooth.memLp_polynomial hΔ hT n).const_mul C).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (by positivity),packet,norm_mul]
  calc
    _ ≤ (1+|(t:ℝ)|)^n*(‖AdmissibleShortRoot.root T Δ (t:ℂ)‖*C) := by
      gcongr
      exact hb q χ t x hx
    _ = _ := by ring

lemma memLp {q : ℕ} {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) :
    MemLp (fun t : Positive => packet T Δ χ j x t) 2 spectral := by
  have hm : AEStronglyMeasurable (fun t : Positive => packet T Δ χ j x t) spectral :=
    ((continuous T Δ χ j hj hx).comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_norm_iff hm).mp
  simpa only [pow_zero,one_mul] using memLp_polynomial hΔ hT χ j hj hx 0

/-- The true spectral Hilbert vector; no realization data are assumed. -/
def vector {q : ℕ} (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : Hspec :=
  (memLp hΔ hT χ j hj hx).toLp (fun t : Positive => packet T Δ χ j x t)

lemma vector_ae {q : ℕ} (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    (vector T Δ hΔ hT χ j hj x hx : Positive→ℂ)=ᵐ[spectral] (fun t => packet T Δ χ j x t) :=
  (memLp hΔ hT χ j hj hx).coeFn_toLp

lemma product {q : ℕ} (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {x y : ℝ} (hy : 0<y) (t : ℝ) :
    packet T Δ χ j x t*conj (packet T Δ χ k y t)=
      (AdmissibleShortTest.test T Δ (t:ℂ)*GL2AFEWeight.weight χ j t x*
        GL2AFEWeight.weight χ k t y)/(Real.cosh (Real.pi*t):ℂ) := by
  rw [packet,packet,map_mul,GL2AFEWeight.weight_conj χ k t hy]
  calc
    _ = (AdmissibleShortRoot.root T Δ (t:ℂ)*conj (AdmissibleShortRoot.root T Δ (t:ℂ)))*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y := by ring
    _ = _ := by rw [AdmissibleShortCommonSeedBessel.root_product];ring

lemma analytic_complexPacket {q : ℕ} {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) :
    AnalyticOnNhd ℂ (complexPacket T Δ χ j x) GL2ExtendedHolomorphy.strip := by
  intro z hz
  exact ((AdmissibleShortRoot.holomorphic hΔ T).analyticAt
    (LowTestGammaProduct.isOpen_strip.mem_nhds hz)).mul
    (GL2ExtendedHolomorphy.analytic_weight χ j hj hx z hz)

end DirichletWeylBound.AFEWeightedShortPacket
