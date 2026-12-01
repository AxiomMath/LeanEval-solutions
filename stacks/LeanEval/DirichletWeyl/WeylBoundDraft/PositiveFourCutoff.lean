module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntegerCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.HSeriesMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveFourCutoff
open Set ProductMellin
open scoped ContDiff

def value (N : Fin 4→ℕ)(x : Space 4) : ℝ := ∏i,PositiveIntegerCutoff.scalar (N i) (x i)

lemma smooth (N : Fin 4→ℕ) : ContDiff ℝ ∞ (value N) :=
  contDiff_prod (fun i _ => (PositiveIntegerCutoff.smooth (N i)).comp (contDiff_coordinate i))

lemma support (N : Fin 4→ℕ) : Function.support (value N)⊆box (fun _=>1/2) (fun i=>(N i:ℝ)+1) := by
  intro x hx i
  apply PositiveIntegerCutoff.support (N i)
  intro he
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) he)

lemma compact (N : Fin 4→ℕ) : HasCompactSupport (value N) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_box _ _) (support N)

def coordinates (v : GlobalHSeries.Index) : Fin 4→ℕ+ := ![v.1.1,v.1.2,v.2.1,v.2.2]

lemma sample (N : Fin 4→ℕ)(v : GlobalHSeries.Index) : value N (HSeriesMellin.point v)=
    if ∀i,(coordinates v i).val≤N i then 1 else 0 := by
  have he (i : Fin 4) : HSeriesMellin.point v i=(coordinates v i:ℝ) := by fin_cases i <;> rfl
  unfold value
  simp_rw [he,PositiveIntegerCutoff.sample]
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

end DirichletWeylBound.PositiveFourCutoff
