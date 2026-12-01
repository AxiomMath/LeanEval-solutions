module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalProfileSpectrum
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic
open scoped ContDiff

lemma mellin_packet {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b)
    (k : Index d) (s : Fin d→ℂ) : MellinConvergent (packet P k) s :=
  mellinConvergent (smooth_packet hP k).continuous (fun _=>by norm_num)
    ((support_subset P k).trans hs) s

lemma sum_mellin {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b)
    (hK : ∀i,4*b i≤(2:ℝ)^K) (s : Fin d→ℂ) :
    (∑k∈packets d K,mellin (packet P k) s)=mellin P s := by
  unfold mellin
  rw [←integral_finsetSum (packets d K) (fun k _=>mellin_packet hP hs k s)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [←Finset.mul_sum]
  congr 1
  simpa only [Finset.sum_apply] using congrFun (sum_packet hs hK) x

lemma tsum_mellin {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b) (s : Fin d→ℂ) :
    (∑'k : Index d,mellin (packet P k) s)=mellin P s := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  rw [tsum_eq_sum (s:=packets d K) (fun k hk=>by rw [packet_eq_zero hs hK hk];simp [mellin])]
  exact sum_mellin hP hs hK s

lemma sum_spectrum {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b)
    (hK : ∀i,4*b i≤(2:ℝ)^K) (σ : Fin d→ℝ) (t : Space d) :
    (∑k∈packets d K,verticalSpectrum (packet P k) σ t)=verticalSpectrum P σ t :=
  sum_mellin hP hs hK (verticalLine σ t)

lemma tsum_spectrum {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b)
    (σ : Fin d→ℝ) (t : Space d) :
    (∑'k : Index d,verticalSpectrum (packet P k) σ t)=verticalSpectrum P σ t :=
  tsum_mellin hP hs (verticalLine σ t)

lemma integrable_spectrum {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b)
    (k : Index d) (σ : Fin d→ℝ) : Integrable (verticalSpectrum (packet P k) σ) :=
  integrable_verticalSpectrum (smooth_packet hP k) (fun _=>by norm_num) ((support_subset P k).trans hs) σ

/-- A literal finite sum of absolute packet spectra is an integrable common dominator. -/
lemma integrable_dominator {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b) (σ : Fin d→ℝ) :
    Integrable (fun t : Space d=>∑k∈packets d K,‖verticalSpectrum (packet P k) σ t‖) :=
  integrable_finsetSum _ (fun k _=>(integrable_spectrum hP hs k σ).norm)

lemma spectrum_le_dominator {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K)
    (σ : Fin d→ℝ) (k : Index d) (t : Space d) :
    ‖verticalSpectrum (packet P k) σ t‖≤∑j∈packets d K,‖verticalSpectrum (packet P j) σ t‖ := by
  by_cases hk : k∈packets d K
  · exact Finset.single_le_sum (fun j _=>norm_nonneg (verticalSpectrum (packet P j) σ t)) hk
  · rw [packet_eq_zero hs hK hk]
    simp only [verticalSpectrum,mellin,Pi.zero_apply,mul_zero,integral_zero,norm_zero]
    exact Finset.sum_nonneg (fun j _=>norm_nonneg _)

/-- Genuine absolute integral control for the infinite family; the zero packets are proved zero. -/
lemma summable_integral_norm {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (σ : Fin d→ℝ) :
    Summable (fun k : Index d=>∫t : Space d,‖verticalSpectrum (packet P k) σ t‖) := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  apply summable_of_ne_finset_zero (s:=packets d K)
  intro k hk
  rw [packet_eq_zero hs hK hk]
  simp [verticalSpectrum,mellin]

lemma integral_tsum_spectrum {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hP : ContDiff ℝ ∞ P) (hs : Function.support P⊆box (fun _=>1/2) b) (σ : Fin d→ℝ) :
    (∑'k : Index d,∫t : Space d,verticalSpectrum (packet P k) σ t)=∫t : Space d,verticalSpectrum P σ t := by
  rw [integral_tsum_of_summable_integral_norm (fun k=>integrable_spectrum hP hs k σ)
    (summable_integral_norm hs σ)]
  exact integral_congr_ae (Filter.Eventually.of_forall (tsum_spectrum hP hs σ))

end DirichletWeylBound.PhysicalProfileSpectrum
