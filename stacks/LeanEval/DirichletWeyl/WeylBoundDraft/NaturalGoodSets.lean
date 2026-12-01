module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodIndexBox
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodSets
open NaturalAdmissibleScales NaturalGoodBounds PhysicalDyadicIndices

/-- Exactly the natural-good scale set, represented within a proved finite envelope. -/
def scales (q : ℕ) (T η d : ℝ) : Finset DyadicSeries.Scale := by
  classical
  exact (NaturalGoodIndexBox.box (q^5)).filter (Good q T η d)

/-- The genuine finite modulus centers; omitted low centers have identically zero windows. -/
def centers (q N : ℕ) : Finset ℕ := (Finset.range N).filter (fun h => (q:ℝ)/2≤(2:ℝ)^h)

/-- Canonical finite base set consumed by the existing original finite offdiagonal. -/
def bases (q : ℕ) (T η : ℝ) (N d : ℕ) : Finset Base := scales q T η d ×ˢ centers q N

lemma mem_scales_good {q : ℕ} {T η d : ℝ} {s : DyadicSeries.Scale}
    (hs : s∈scales q T η d) : Good q T η d s := by
  classical
  exact (Finset.mem_filter.mp hs).2

lemma mem_scales {q : ℕ} (hq : 2≤q) {T η d : ℝ} (hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    (hd : 1≤d) {s : DyadicSeries.Scale} : s∈scales q T η d ↔ Good q T η d s := by
  classical
  constructor
  · exact mem_scales_good
  · intro hs
    have hh := scales_le_fifth hq hT hTq hη hd s hs
    apply Finset.mem_filter.mpr
    refine ⟨NaturalGoodIndexBox.mem_box_of_pow_le ?_ ?_ ?_,hs⟩
    · have h0 : (2:ℝ)^s.1.1≤(q:ℝ)^5 := hh 0
      exact_mod_cast h0
    · have h1 : (2:ℝ)^s.1.2≤(q:ℝ)^5 := hh 1
      exact_mod_cast h1
    · have h2 : (2:ℝ)^s.2≤(q:ℝ)^5 := hh 2
      exact_mod_cast h2

lemma mem_centers {q N h : ℕ} : h∈centers q N ↔ h<N ∧ (q:ℝ)/2≤(2:ℝ)^h := by
  simp only [centers,Finset.mem_filter,Finset.mem_range]

lemma mem_bases {q N d : ℕ} {T η : ℝ} {p : Base} : p∈bases q T η N d ↔
    p.1∈scales q T η d ∧ p.2∈centers q N := Finset.mem_product

lemma base_scale_bound {q : ℕ} (hq : 2≤q) {T η : ℝ} (hT : 0≤T) (hTq : T≤q) (hη : η≤1)
    {N d : ℕ} (hd : 1≤d) {L : ℝ} (hL : 5≤L) (hN : (2:ℝ)^N≤(q:ℝ)^L)
    {p : Base} (hp : p∈bases q T η N d) (i : Fin 4) : (2:ℝ)^(zeroEncode p i)≤(q:ℝ)^L := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hs := scales_le_fifth hq hT hTq hη hd' p.1 (mem_scales_good (mem_bases.mp hp).1)
  have h5 : (q:ℝ)^5≤(q:ℝ)^L := by
    rw [← Real.rpow_natCast (q:ℝ) 5]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hL
  have hc : (2:ℝ)^p.2≤(q:ℝ)^L :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (mem_centers.mp (mem_bases.mp hp).2).1.le).trans hN
  fin_cases i
  · exact (hs 0).trans h5
  · exact (hs 1).trans h5
  · exact (hs 2).trans h5
  · exact hc

lemma low_window_zero {q : ℕ} [NeZero q] {h : ℕ} (hlow : (2:ℝ)^h<(q:ℝ)/2) (r : ℕ+) :
    DyadicPartition.window (((q*r.val:ℕ):ℝ)/(2:ℝ)^h)=0 := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hr : (1:ℝ)≤r := by exact_mod_cast r.property
  apply DyadicPartition.window_zero_right
  apply (le_div_iff₀ (by positivity)).mpr
  have hh : (q:ℝ)≤q*(r:ℝ) := le_mul_of_one_le_right hq.le hr
  push_cast
  linarith

end DirichletWeylBound.NaturalGoodSets
