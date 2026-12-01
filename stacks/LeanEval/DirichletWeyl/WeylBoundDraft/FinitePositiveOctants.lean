module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveFourReindex
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePositiveOctants
open HOctantPoisson

/-- All positive frequencies in the exact finite cube. -/
def box (M : ℕ) : Finset PositiveFrequency := Fintype.piFinset (fun _ : Fin 3=>PositiveFourReindex.initial M)

lemma mem_box (M : ℕ)(n : PositiveFrequency) : n∈box M ↔ ∀i,(n i).val≤M := by
  simp only [box,Fintype.mem_piFinset,PositiveFourReindex.mem_initial]

lemma abs_signed (b : Bool)(k : ℕ+) : |(signed b k:ℝ)|=(k:ℝ) := by
  cases b <;> simp [signed]

lemma mem_octant_box (M : ℕ)(e : Signs)(n : PositiveFrequency) :
    octant e n∈FrequencyLatticeTail.box (M:ℝ) ↔ n∈box M := by
  rw [FrequencyLatticeTail.mem_box,mem_box]
  simp only [octant,abs_signed]
  exact forall_congr' (fun i=>by exact_mod_cast (Iff.rfl : (n i).val≤M ↔ (n i).val≤M))

/-- Exact finite zero/eight-octant partition; the zero term counts overlaps and the origin once. -/
theorem sum_eq_zero_add_octants (M : ℕ)(f : Frequency→ℂ) :
    (∑m∈FrequencyLatticeTail.box (M:ℝ),f m)=
      (∑m∈FrequencyLatticeTail.box (M:ℝ),zeroPart f m)+∑e : Signs,∑n∈box M,f (octant e n) := by
  classical
  let g : Frequency→ℂ := fun m=>if m∈FrequencyLatticeTail.box (M:ℝ) then f m else 0
  have hg : Summable g := summable_of_ne_finset_zero (s:=FrequencyLatticeTail.box (M:ℝ))
    (fun m hm=>by simp [g,hm])
  have h := HOctantPoisson.tsum_eq_zero_add_octants hg
  have he : (∑'m,g m)=∑m∈FrequencyLatticeTail.box (M:ℝ),f m := by
    rw [tsum_eq_sum (s:=FrequencyLatticeTail.box (M:ℝ)) (fun m hm=>by simp [g,hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp [g,hm]
  have hz : (∑'m,zeroPart g m)=∑m∈FrequencyLatticeTail.box (M:ℝ),zeroPart f m := by
    rw [tsum_eq_sum (s:=FrequencyLatticeTail.box (M:ℝ)) (fun m hm=>by simp [zeroPart,g,hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp [zeroPart,g,hm]
  have ho (e : Signs) : (∑'n,g (octant e n))=∑n∈box M,f (octant e n) := by
    rw [tsum_eq_sum (s:=box M) (fun n hn=>by simp [g,mem_octant_box,hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp [g,mem_octant_box,hn]
  simpa only [he,hz,ho] using h

lemma box_reindex (R M : ℕ)(f : GlobalHSeries.Index→ℂ) :
    (∑v∈PositiveFourReindex.box ![M,M,M,R],f v)=
      ∑r∈PositiveFourReindex.initial R,∑n∈box M,f ((n 0,n 1),(n 2,r)) := by
  classical
  rw [←Finset.sum_product' ]
  symm
  apply Finset.sum_bij (fun p _ => PositiveFourReindex.equivalence p)
  · intro p hp
    obtain ⟨hr,hn⟩ := Finset.mem_product.mp hp
    rw [PositiveFourReindex.mem_initial] at hr
    rw [mem_box] at hn
    rw [PositiveFourReindex.mem_box]
    intro i
    fin_cases i
    · exact hn 0
    · exact hn 1
    · exact hn 2
    · exact hr
  · intro p hp q hq he
    exact PositiveFourReindex.equivalence.injective he
  · intro v hv
    refine ⟨PositiveFourReindex.equivalence.symm v,?_,PositiveFourReindex.equivalence.apply_symm_apply v⟩
    rw [PositiveFourReindex.mem_box] at hv
    apply Finset.mem_product.mpr
    constructor
    · exact (PositiveFourReindex.mem_initial R _).mpr (hv 3)
    · rw [mem_box]
      intro i
      fin_cases i
      · exact hv 0
      · exact hv 1
      · exact hv 2
  · intro p hp
    rfl

end DirichletWeylBound.FinitePositiveOctants
