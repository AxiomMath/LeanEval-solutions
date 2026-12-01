module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteDyadicCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalProfileDyadic
open Real Complex MeasureTheory Set ProductMellin
open scoped ContDiff

abbrev Index (d : ℕ) := Fin d→ℕ

def scales {d : ℕ} (k : Index d) (i : Fin d) : ℝ := (2:ℝ)^(k i)/2

def weight {d : ℕ} (k : Index d) (x : Space d) : ℝ :=
  ∏i,DyadicPartition.piece (k i) (2*x i)

def packet {d : ℕ} (P : Space d→ℂ) (k : Index d) (x : Space d) : ℂ :=
  (weight k x:ℂ)*P x

def packets (d K : ℕ) : Finset (Index d) := Fintype.piFinset (fun _=>Finset.range K)

lemma mem_packets {d K : ℕ} {k : Index d} : k∈packets d K ↔ ∀i,k i<K := by
  simp [packets,Fintype.mem_piFinset]

lemma scales_pos {d : ℕ} (k : Index d) (i : Fin d) : 0<scales k i := by unfold scales;positivity

lemma weight_nonneg {d : ℕ} (k : Index d) (x : Space d) : 0≤weight k x :=
  Finset.prod_nonneg (fun _i _=>DyadicPartition.piece_nonneg _ _)

lemma weight_le_one {d : ℕ} (k : Index d) (x : Space d) : weight k x≤1 := by
  apply Finset.prod_le_one₀
  · intro i _;exact DyadicPartition.piece_nonneg _ _
  · intro i _;exact DyadicPartition.window_le_one _

lemma smooth_weight {d : ℕ} (k : Index d) : ContDiff ℝ ∞ (weight k) :=
  contDiff_prod (fun i _=>(DyadicPartition.contDiff_piece (k i)).comp
    (contDiff_const.mul (contDiff_coordinate i)))

lemma smooth_packet {d : ℕ} {P : Space d→ℂ} (hP : ContDiff ℝ ∞ P) (k : Index d) :
    ContDiff ℝ ∞ (packet P k) :=
  (Complex.ofRealCLM.contDiff.comp (smooth_weight k)).mul hP

lemma support_subset {d : ℕ} (P : Space d→ℂ) (k : Index d) :
    Function.support (packet P k)⊆Function.support P := by
  intro x hx hp
  exact hx (by simp [packet,hp])

/-- Every actual coordinate, including the modulus coordinate, stays in its dyadic support. -/
lemma support_scales {d : ℕ} (P : Space d→ℂ) (k : Index d) :
    Function.support (packet P k)⊆box (fun i=>scales k i/2) (fun i=>2*scales k i) := by
  intro x hx i
  have hw : weight k x≠0 := by intro h;exact hx (by simp [packet,h])
  have hi : DyadicPartition.piece (k i) (2*x i)≠0 :=
    (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
  have h := DyadicPartition.piece_support (k i) (2*x i) hi
  dsimp [scales]
  constructor <;> linarith

lemma exists_cutoff {d : ℕ} (b : Fin d→ℝ) : ∃K : ℕ,∀i,4*b i≤(2:ℝ)^K := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (∑i,|4*b i|) (by norm_num : (1:ℝ)<2)
  refine ⟨K,fun i=>?_⟩
  have hi : |4*b i|≤∑j,|4*b j| := Finset.single_le_sum (fun j _=>abs_nonneg (4*b j)) (Finset.mem_univ i)
  exact (le_abs_self _).trans (hi.trans hK.le)

/-- On the full continuous support x_i>=1/2, these doubled windows form a finite partition of unity. -/
lemma sum_weight {d K : ℕ} {x : Space d} (hx : ∀i,1/2≤x i) (hK : ∀i,4*x i≤(2:ℝ)^K) :
    (∑k∈packets d K,weight k x)=1 := by
  unfold packets weight
  rw [←Finset.prod_univ_sum (fun _ : Fin d=>Finset.range K) (fun i n=>DyadicPartition.piece n (2*x i))]
  apply Finset.prod_eq_one
  intro i _
  rw [DyadicPartition.sum_range_piece]
  rw [DyadicPartition.cutoff_zero (x:=2*(2*x i)) (by linarith [hx i]),sub_zero]
  apply DyadicPartition.cutoff_one
  apply (div_le_one (by positivity : (0:ℝ)<2^K)).mpr
  linarith [hK i]

/-- Compact support supplies a single finite packet set for every x. -/
lemma packet_eq_zero {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K)
    {k : Index d} (hk : k∉packets d K) : packet P k=0 := by
  classical
  funext x
  by_cases hx : P x=0
  · simp [packet,hx]
  · have hsx := hs hx
    have hbad : ∃i,K≤k i := by simpa only [mem_packets,not_forall,not_lt] using hk
    obtain ⟨i,hi⟩ := hbad
    have hz : DyadicPartition.piece (k i) (2*x i)=0 := by
      apply DyadicPartition.piece_zero_of_scale
      have hb := (hK i).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi)
      linarith [(hsx i).2]
    have hw : weight k x=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [packet,hw]

/-- Exact original-profile reconstruction holds as a function, before any projection. -/
lemma sum_packet {d K : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) (hK : ∀i,4*b i≤(2:ℝ)^K) :
    (∑k∈packets d K,packet P k)=P := by
  classical
  funext x
  simp only [Finset.sum_apply,packet,←Finset.sum_mul,←Complex.ofReal_sum]
  by_cases hx : P x=0
  · simp [hx]
  · have hb := hs hx
    rw [sum_weight (fun i=>(hb i).1) (fun i=>by linarith [(hb i).2,hK i])]
    simp

lemma finite_support {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) :
    (Function.support (packet P)).Finite := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  apply (packets d K).finite_toSet.subset
  intro k hk
  by_contra hn
  exact hk (packet_eq_zero hs hK hn)

/-- The infinite packet sum is actually uniformly finite on the original compact profile. -/
lemma tsum_packet {d : ℕ} {P : Space d→ℂ} {b : Fin d→ℝ}
    (hs : Function.support P⊆box (fun _=>1/2) b) : (∑'k : Index d,packet P k)=P := by
  obtain ⟨K,hK⟩ := exists_cutoff b
  rw [tsum_eq_sum (s:=packets d K) (fun k hk=>packet_eq_zero hs hK hk)]
  exact sum_packet hs hK

end DirichletWeylBound.PhysicalProfileDyadic
