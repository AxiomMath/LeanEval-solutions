module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalSmoothModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOffDiagonalBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodAssembly
open Complex NaturalGoodModulus

/-- The actual paired good series has exactly its canonical finite spatial support. -/
lemma kept_finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hη : η≤1) (r : ℕ+) :
    NaturalSmoothModulus.kept χ T η r=
      ∑d∈Finset.Icc 1 (q^3),if d.Coprime q then (PrimalOuterDecay.coefficient d:ℂ)*
        ∑s∈NaturalGoodSets.scales q T η d,(original χ T d s false r+original χ T d s true r) else 0 := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  unfold NaturalSmoothModulus.kept
  rw [Summable.tsum_add (NaturalGoodSeries.summable_kept χ T η hq hT hTq false).of_norm
    (NaturalGoodSeries.summable_kept χ T η hq hT hTq true).of_norm]
  rw [NaturalGoodSeries.sum_kept_eq_finite χ T η hq hT hTq hη false,
    NaturalGoodSeries.sum_kept_eq_finite χ T η hq hT hTq hη true,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold NaturalGoodSeries.row
  split_ifs <;> simp only [Finset.sum_add_distrib,mul_add,add_zero,original]

/-- Exact identification with the original finite spatial offdiagonal, including all zero patterns. -/
theorem value_eq_original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hη : η≤1) (N : ℕ) :
    ModulusWindowSum.value q N (NaturalSmoothModulus.kept χ T η)=
      FiniteOriginalPoisson.original χ T (q^3)
        (fun d => PhysicalDyadicIndices.zeros (NaturalGoodSets.bases q T η N d)) := by
  rw [finite_original_eq]
  have hv : ModulusWindowSum.value q N (NaturalSmoothModulus.kept χ T η)=
      ∑h∈Finset.range N,windowSum q h (NaturalSmoothModulus.kept χ T η) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [windowSum_eq_tsum]
    simp only [Nat.cast_mul]
  rw [hv]
  rw [funext (kept_finite χ T η hq hT hTq hη)]
  simp_rw [windowSum_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · simp only [windowSum_mul,windowSum_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold NaturalGoodSets.bases
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_centers]
  · simp only [windowSum_zero,Finset.sum_const_zero]

/-- The original volume and product admissibility follows from the true natural eta/2 constraints. -/
lemma bases_admissible {q : ℕ} [NeZero q] (hq : 2≤q) {T η : ℝ} (hT : 0≤T) (hη : 0≤η)
    {N d : ℕ} (hd : 1≤d) {p : PhysicalDyadicIndices.Base}
    (hp : p∈NaturalGoodSets.bases q T (η/2) N d) : OriginalOffDiagonalBound.admissible q T η p := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by positivity
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hs := NaturalGoodSets.mem_scales_good (NaturalGoodSets.mem_bases.mp hp).1
  refine ⟨(NaturalGoodSets.mem_centers.mp (NaturalGoodSets.mem_bases.mp hp).2).2,?_,?_⟩
  · have hv := NaturalAdmissibleScales.good_volume hT hd' p.1 hs
    simpa only [show 2*(η/2)=η by ring,NormalizedMinusEstimate.volumeScale] using hv
  · apply (NaturalAdmissibleScales.good_product hd' p.1 hs).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (q:ℝ)^(η/2) ≤ (q:ℝ)^(η+η) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = ((q:ℝ)^η)^2 := by rw [Real.rpow_add hq0,pow_two]

/-- The genuine finite-window natural-good original series has the original offdiagonal bound.
The finite-field cancellation input, cube-freeness and primitive character are explicit. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ∀N : ℕ,(2:ℝ)^N≤(q:ℝ)^L →
      ‖ModulusWindowSum.value q N (NaturalSmoothModulus.kept χ T η)‖≤K*T^38*(q:ℝ)^ε := by
  let E : ℝ := max 5 L
  have h5 : (5:ℝ)≤E := le_max_left _ _
  have hL : (L:ℝ)≤E := le_max_right _ _
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hb⟩ :=
    OriginalOffDiagonalBound.exists_bound hA hprime (show 0≤E by linarith) hε
  refine ⟨η/2,Q₀,K,by positivity,by linarith,hQ₀,hK,?_⟩
  intro q _ hq hqc hqQ χ hχ T hT hTq N hN
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hcap : (2:ℝ)^N≤(q:ℝ)^E := hN.trans (by
    rw [← Real.rpow_natCast (q:ℝ) L]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hL)
  rw [value_eq_original χ T (η/2) hq hT hTq (by linarith) N]
  refine hb q hq hqc hqQ χ hχ T hT hTq (q^3) ?_ (NaturalGoodSets.bases q T (η/2) N) ?_ ?_
  · push_cast
    rw [← Real.rpow_natCast (q:ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num;linarith)
  · intro d hd p hp i
    exact NaturalGoodSets.base_scale_bound hq (by linarith) hTq (by linarith)
      (Finset.mem_Icc.mp hd).1 h5 hcap hp i
  · intro d hd _ p hp
    exact bases_admissible hq (by linarith) hη.le (Finset.mem_Icc.mp hd).1 hp

end DirichletWeylBound.NaturalGoodAssembly
