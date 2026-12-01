module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalProductShift
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalResidueExpansion
open Complex Real MeasureTheory ProductMellin PrincipalResidueStrata
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Upper lines for coordinates in U, lower lines for every other free coordinate. -/
def sides (c : ℝ) (U : Finset (Fin 4)) (i : Fin 4) : ℝ := if i ∈ U then 1+c else 1-c

theorem sides_insert (c : ℝ) (U : Finset (Fin 4)) (j : Fin 4) :
    sides c (insert j U) = Function.update (sides c U) j (1+c) := by
  funext i
  by_cases hi : i=j
  · subst i; simp [sides]
  · simp [sides,hi]

theorem update_sides_lower (c : ℝ) (U : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ U) :
    Function.update (sides c U) j (1-c) = sides c U := by
  have h : sides c U j = 1-c := by simp [sides,hj]
  rw [← h,Function.update_eq_self]

/-- Every actual stratum on these mixed lines is absolutely integrable. -/
theorem integrable_sides (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (S U : Finset (Fin 4)) :
    Integrable (integrand χ f S (sides c U)) := by
  refine integrable_integrand hq χ hχ hf ha hsupp S _ ?_ hc ?_
  · intro i; unfold sides; split <;> linarith
  · intro i
    unfold sides
    split
    · simp [abs_of_pos hc]
    · have he : 1-c-1 = -c := by ring
      simp [he,abs_of_pos hc]

/-- The proved analytic coordinate recursion specialized to mixed upper/lower lines. -/
theorem sides_step (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (S U : Finset (Fin 4)) (j : Fin 4) (hjS : j ∉ S) (hjU : j ∉ U) :
    integral χ f S (sides c (insert j U)) = integral χ f S (sides c U) +
      (2*π : ℂ)*integral χ f (insert j S) (sides c U) := by
  rw [sides_insert]
  have h := PrincipalProductShift.coordinate_residue hq χ hχ hf ha hsupp hc hc' S j hjS (sides c U)
  rw [update_sides_lower c U j hjU] at h
  apply h
  · intro i; unfold sides; split <;> linarith
  · intro i
    unfold sides
    split
    · simp [abs_of_pos hc]
    · have he : 1-c-1 = -c := by ring
      simp [he,abs_of_pos hc]

/-- The exact finite residue expansion over all subsets of the moved coordinates. -/
theorem subset_expansion (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (S U : Finset (Fin 4)) (hSU : Disjoint S U) :
    integral χ f S (sides c U) =
      ∑ R ∈ U.powerset, (2*π : ℂ)^R.card * integral χ f (S ∪ R) (sides c ∅) := by
  induction U using Finset.induction_on generalizing S with
  | empty => simp
  | @insert j U hjU ih =>
    have hjS : j ∉ S := fun hj => Finset.disjoint_left.mp hSU hj (Finset.mem_insert_self j U)
    have hd : Disjoint S U := hSU.mono_right (Finset.subset_insert j U)
    have hd' : Disjoint (insert j S) U := by simp [Finset.disjoint_insert_left,hjU,hd]
    rw [sides_step hq χ hχ hf ha hsupp hc hc' S U j hjS hjU,
      ih S hd,ih (insert j S) hd',Finset.sum_powerset_insert hjU]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R hR
    have hjR : j ∉ R := fun hj => hjU ((Finset.mem_powerset.mp hR) hj)
    rw [Finset.card_insert_of_notMem hjR,Finset.union_insert,Finset.insert_union,pow_succ]
    ring

/-- All sixteen true residue strata, with the correct (2*pi)^card S coefficients. -/
theorem full_expansion (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) :
    integral χ f ∅ (fun _ => 1+c) =
      ∑ S : Finset (Fin 4), (2*π : ℂ)^S.card * integral χ f S (fun _ => 1-c) := by
  have hu : sides c Finset.univ = fun _ => 1+c := by funext i; simp [sides]
  have he : sides c ∅ = fun _ => 1-c := by funext i; simp [sides]
  simpa only [hu,he,Finset.empty_union,Finset.powerset_univ] using subset_expansion hq χ hχ hf ha hsupp hc hc' ∅ Finset.univ (by simp)

end DirichletWeylBound.PrincipalResidueExpansion
