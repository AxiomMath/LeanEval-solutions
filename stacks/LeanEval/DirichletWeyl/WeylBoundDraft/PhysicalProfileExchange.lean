module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.HSeriesMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalProfileExchange
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic
open scoped ContDiff

variable {q : ℕ} [NeZero q]

lemma term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space 4→ℂ) (k : Index 4) (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ w (packet P k) z =
      (weight k (HSeriesMellin.point z):ℂ)*HSeriesMellin.weightedTerm χ w P z := by
  unfold HSeriesMellin.weightedTerm packet
  ring

lemma norm_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space 4→ℂ) (k : Index 4) (z : GlobalHSeries.Index) :
    ‖HSeriesMellin.weightedTerm χ w (packet P k) z‖ =
      weight k (HSeriesMellin.point z)*‖HSeriesMellin.weightedTerm χ w P z‖ := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]

lemma norm_term_le (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space 4→ℂ) (k : Index 4) (z : GlobalHSeries.Index) :
    ‖HSeriesMellin.weightedTerm χ w (packet P k) z‖ ≤ ‖HSeriesMellin.weightedTerm χ w P z‖ := by
  rw [norm_term]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one _ _)

lemma sum_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} {K : ℕ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K)
    (z : GlobalHSeries.Index) :
    (∑k∈packets 4 K,HSeriesMellin.weightedTerm χ w (packet P k) z)=
      HSeriesMellin.weightedTerm χ w P z := by
  simp only [HSeriesMellin.weightedTerm,←Finset.mul_sum]
  congr 1
  simpa only [Finset.sum_apply] using congrFun (sum_packet hs hK) (HSeriesMellin.point z)

/-- Positivity of the true partition gives exact absolute mass, not merely domination. -/
lemma sum_norm_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} {K : ℕ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K)
    (z : GlobalHSeries.Index) :
    (∑k∈packets 4 K,‖HSeriesMellin.weightedTerm χ w (packet P k) z‖)=
      ‖HSeriesMellin.weightedTerm χ w P z‖ := by
  simp only [norm_term,←Finset.sum_mul]
  by_cases hp : P (HSeriesMellin.point z)=0
  · simp [HSeriesMellin.weightedTerm,hp]
  · have hb := hs hp
    rw [sum_weight (fun i=>(hb i).1) (fun i=>by linarith [(hb i).2,hK i]),one_mul]

lemma summable_norm_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) (k : Index 4) :
    Summable (fun z=>‖HSeriesMellin.weightedTerm χ w (packet P k) z‖) :=
  (HSeriesMellin.summable_norm_weightedTerm χ w hP (fun _=>by norm_num) hs
    (fun _=>2) (fun _=>by norm_num)).of_nonneg_of_le (fun _=>norm_nonneg _) (norm_term_le χ w P k)

/-- The two-index family is absolutely summable before any spectral projection. -/
lemma summable_norm_joint (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) :
    Summable (fun p : Index 4×GlobalHSeries.Index=>‖HSeriesMellin.weightedTerm χ w (packet P p.1) p.2‖) := by
  apply (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr
  refine ⟨summable_norm_term χ w hP hs,?_⟩
  obtain ⟨K,hK⟩ := exists_cutoff b
  apply summable_of_ne_finset_zero (s:=packets 4 K)
  intro k hk
  change (∑'z,‖HSeriesMellin.weightedTerm χ w (packet P k) z‖)=0
  rw [packet_eq_zero hs hK hk]
  simp [HSeriesMellin.weightedTerm]

lemma sum_series (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} {K : ℕ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K) :
    (∑k∈packets 4 K,∑'z,HSeriesMellin.weightedTerm χ w (packet P k) z)=
      ∑'z,HSeriesMellin.weightedTerm χ w P z := by
  rw [←Summable.tsum_finsetSum (fun k _=>(summable_norm_term χ w hP hs k).of_norm)]
  exact tsum_congr (sum_term χ w hs hK)

lemma sum_absolute_mass (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} {K : ℕ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K) :
    (∑k∈packets 4 K,∑'z,‖HSeriesMellin.weightedTerm χ w (packet P k) z‖)=
      ∑'z,‖HSeriesMellin.weightedTerm χ w P z‖ := by
  rw [←Summable.tsum_finsetSum (fun k _=>summable_norm_term χ w hP hs k)]
  exact tsum_congr (sum_norm_term χ w hs hK)

lemma tsum_series (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) :
    (∑'k : Index 4,∑'z,HSeriesMellin.weightedTerm χ w (packet P k) z)=
      ∑'z,HSeriesMellin.weightedTerm χ w P z := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  rw [tsum_eq_sum (s:=packets 4 K) (fun k hk=>by rw [packet_eq_zero hs hK hk];simp [HSeriesMellin.weightedTerm])]
  exact sum_series χ w hP hs hK

lemma tsum_absolute_mass (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    {P : Space 4→ℂ} {b : Fin 4→ℝ} (hP : ContDiff ℝ ∞ P)
    (hs : Function.support P⊆box (fun _=>1/2) b) :
    (∑'k : Index 4,∑'z,‖HSeriesMellin.weightedTerm χ w (packet P k) z‖)=
      ∑'z,‖HSeriesMellin.weightedTerm χ w P z‖ := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  rw [tsum_eq_sum (s:=packets 4 K) (fun k hk=>by rw [packet_eq_zero hs hK hk];simp [HSeriesMellin.weightedTerm])]
  exact sum_absolute_mass χ w hP hs hK

end DirichletWeylBound.PhysicalProfileExchange
