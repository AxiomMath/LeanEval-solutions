module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroNumerology

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroDyadicCover
open Real

/-- A bounded positive ratio admits a finite dyadic cover with explicit endpoints. -/
lemma exists_index (n : ℕ) {x : ℝ} (hx : 1≤x) (hupper : x≤(2:ℝ)^(n+1)) :
    ∃j : ℕ,j≤n ∧ (2:ℝ)^j≤x ∧ x≤(2:ℝ)^(j+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hx,hupper⟩
  | succ n ih =>
    by_cases h : x≤(2:ℝ)^(n+1)
    · obtain ⟨j,hj,hlo,hhi⟩ := ih h
      exact ⟨j,Nat.le_succ_of_le hj,hlo,hhi⟩
    · exact ⟨n+1,le_rfl,(lt_of_not_ge h).le,hupper⟩

/-- The actual constant factor 256 costs exactly eight shells. -/
lemma exists_eight {x : ℝ} (hx : 1≤x) (hupper : x≤256) :
    ∃j∈Finset.range 8,(2:ℝ)^j≤x ∧ x≤(2:ℝ)^(j+1) := by
  obtain ⟨j,hj,hlo,hhi⟩ := exists_index 7 hx (by norm_num;exact hupper)
  exact ⟨j,Finset.mem_range.mpr (by omega),hlo,hhi⟩

/-- A finite cover may overlap; nonnegativity ensures no selected arithmetic term is lost. -/
lemma sum_le_sum_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (J : Finset β) (P : β → α → Prop) [∀j,DecidablePred (P j)]
    (f : α → ℝ) (hf : ∀a∈s,0≤f a) (hcover : ∀a∈s,∃j∈J,P j a) :
    (∑a∈s,f a)≤∑j∈J,∑a∈s.filter (P j),f a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨j,hj,hP⟩ := hcover a ha
  have h : f a≤∑j∈J,if P j a then f a else 0 := by
    calc
      f a = if P j a then f a else 0 := by simp [hP]
      _ ≤ _ := Finset.single_le_sum (s:=J) (a:=j) (f:=fun i=>if P i a then f a else 0) (by
        intro i hi
        by_cases h : P i a
        · simpa only [h,ite_true] using hf a ha
        · simp only [h,ite_false,le_refl]) hj
  exact h

/-- Literal positive moduli between C0 and 256*C0 fit the eight selected dyadic shells. -/
lemma modulus_cover (q : ℕ) {C0 : ℝ} (hC0 : 0<C0) (s : Finset ℕ)
    (hs : ∀r∈s,C0≤(q:ℝ)*r ∧ (q:ℝ)*r≤256*C0) :
    ∀r∈s,∃j∈Finset.range 8,C0*(2:ℝ)^j≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*(C0*(2:ℝ)^j) := by
  intro r hr
  have hratio : 1≤(q:ℝ)*r/C0 := (le_div_iff₀ hC0).mpr (by simpa using (hs r hr).1)
  have hratio' : (q:ℝ)*r/C0≤256 := (div_le_iff₀ hC0).mpr (by simpa [mul_comm] using (hs r hr).2)
  obtain ⟨j,hj,hlo,hhi⟩ := exists_eight hratio hratio'
  refine ⟨j,hj,?_,?_⟩
  · simpa [mul_comm] using (le_div_iff₀ hC0).mp hlo
  · have h := (div_le_iff₀ hC0).mp hhi
    rw [pow_succ] at h
    nlinarith

end DirichletWeylBound.ZeroDyadicCover
