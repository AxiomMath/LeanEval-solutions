module

public import CFSG.LieType.Chevalley.RootCommutator
public import CFSG.LieType.Chevalley.RootCommutatorReduction

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Steinberg.Adjoint

/-- When the commutator of root groups `α, β` is a single factor `(1,1)`, its constant is not
`±2`.  (Predicate version of `HasCommFormula`, stable under the Weyl group.) -/
def NotTwoFormula (α β : Fin Tag.G2.rank → ℤ) : Prop :=
  ∃ C : ℕ × ℕ → ℤ, (commPairs .G2 α β = [(1, 1)] → ∀ p ∈ commPairs .G2 α β, |C p| ≠ 2) ∧
    (rootOperatorFamily .G2).CommFormula α β C

theorem NotTwoFormula.simple_smul {α β : Fin Tag.G2.rank → ℤ} (h : NotTwoFormula α β)
    (i : Fin Tag.G2.rank) : NotTwoFormula (simple .G2 i • α) (simple .G2 i • β) := by
  obtain ⟨C, hC, hF⟩ := h
  refine ⟨_, fun hp p hpm => ?_, hF.simple_smul i⟩
  rw [commPairs_smul] at hp hpm
  have := hC hp p hpm
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, (rootOperatorFamily .G2).abs_signVec,
    (rootOperatorFamily .G2).abs_signVec, (rootOperatorFamily .G2).abs_signVec,
    one_pow, one_pow, one_mul, one_mul, one_mul]
  exact this

theorem NotTwoFormula.smul {α β : Fin Tag.G2.rank → ℤ} (h : NotTwoFormula α β)
    (w : WeylGroup .G2) : NotTwoFormula (w • α) (w • β) := by
  induction w using (coxeterSystem .G2).simple_induction_left with
  | one => simpa using h
  | mul_simple_left w i ih =>
    rw [mul_smul, mul_smul]
    exact ih.simple_smul i

theorem repsOf_G2_notTwo : (repsOf .G2).all (fun r =>
    (r.2.2.map fun f => (f.1, f.2.1)) != [(1, 1)] ||
      r.2.2.all fun f => f.2.2.2.natAbs != 2) = true := by
  decide +kernel

theorem notTwoFormula_rep {r : ℕ × ℕ × List Factor} (hr : r ∈ repsOf .G2) :
    NotTwoFormula ((Tag.rootCertificate .G2).root r.1) ((Tag.rootCertificate .G2).root r.2.1) := by
  have hnd := keys_nodup_of_mem_repsOf hr
  have hkeys := (repShape_spec hr).2.2.1
  have hchk := repsOf_G2_notTwo
  rw [List.all_eq_true] at hchk
  have hr' := hchk r hr
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, bne_iff_ne] at hr'
  refine ⟨factorConst r.2.2, fun hp p hpm => ?_, commFormula_rep hr⟩
  have hp' : r.2.2.map (fun f => (f.1, f.2.1)) = [(1, 1)] := hkeys.trans hp
  rw [← hkeys, List.mem_map] at hpm
  obtain ⟨f, hf, rfl⟩ := hpm
  rw [factorConst_of_mem hnd hf]
  rcases hr' with h | h
  · exact absurd hp' h
  · have := h f hf
    rw [Int.abs_eq_natAbs]
    intro h2
    exact this (by exact_mod_cast h2)

theorem notTwoFormula_of_isRoot {α β : Fin Tag.G2.rank → ℤ} (hα : IsRoot .G2 α)
    (hβ : IsRoot .G2 β) (hne : α ≠ β) (hne' : α ≠ -β) : NotTwoFormula α β := by
  obtain ⟨r, hr, w, rfl, rfl⟩ := exists_smul_rep hα hβ hne hne'
  exact (notTwoFormula_rep hr).smul w

/-- The exact structure constant of a single-factor `G2` commutator is not `±2`. -/
theorem abs_commConst_G2_ne_two {α β : Fin Tag.G2.rank → ℤ} (hα : IsRoot .G2 α)
    (hβ : IsRoot .G2 β) (hne : α ≠ β) (hne' : α ≠ -β) (hp : commPairs .G2 α β = [(1, 1)]) :
    |commConst .G2 α β (1, 1)| ≠ 2 := by
  obtain ⟨C, hC, hF⟩ := notTwoFormula_of_isRoot hα hβ hne hne'
  have e1 := pinnedX_commFormula_of_commFormula hα hβ hF ℤ 1 1
  have e2 := (commConst_spec hα hβ hne hne').2 ℤ 1 1
  rw [hp] at e1 e2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow,
    one_smul, Int.cast_id] at e1 e2
  have h := pinnedX_injective .G2 ℤ _ (e2.symm.trans e1)
  have hC1 := hC hp (1, 1) (by rw [hp]; exact List.mem_singleton_self _)
  rw [h]
  simp only [pow_one, abs_mul, abs_pinnedFamilySign, one_mul]
  exact_mod_cast hC1

end CFSG.Applications.LeanEval.FiveTransitive
