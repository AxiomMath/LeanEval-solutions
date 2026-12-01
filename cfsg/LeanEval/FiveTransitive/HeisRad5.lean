module

public import LeanEval.FiveTransitive.HeisRad4
public import LeanEval.FiveTransitive.Lie2AIsoBound

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HR

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HR K F I) [Fintype I]

/-- A nonzero functional `F → ZMod p` killing a proper subgroup gives a nondegenerate reflexive
biadditive form on `F^I`, killing the pairs whose `B`-value is in the subgroup. -/
theorem exists_form {p : ℕ} [Fact p.Prime] [Module (ZMod p) F] (Z0' : AddSubgroup F)
    (hZ0' : Z0' ≠ ⊤) :
    ∃ β : (I → F) →+ (I → F) →+ ZMod p, (∀ v, (∀ w, β v w = 0) → v = 0) ∧
      (∀ v w, β v w = 0 → β w v = 0) ∧ ∀ v w, D.B v w ∈ Z0' → β v w = 0 := by
  classical
  have hlt : AddSubgroup.toZModSubmodule p Z0' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    apply hZ0'
    rw [eq_top_iff]
    intro c _
    have : c ∈ AddSubgroup.toZModSubmodule p Z0' := by rw [h]; trivial
    exact this
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨u, hu⟩ : ∃ u, l u ≠ 0 := by
    by_contra h
    push Not at h
    exact hl0 (LinearMap.ext h)
  have hker : ∀ c ∈ Z0', l c = 0 := fun c hc => hl (show c ∈ AddSubgroup.toZModSubmodule p Z0' from hc)
  let β1 : (I → F) → ((I → F) →+ ZMod p) := fun v => AddMonoidHom.mk' (fun w => l (D.B v w)) (by
      intro w w'; rw [D.B_add_right, map_add])
  have hβ1 : ∀ v v', β1 (v + v') = β1 v + β1 v' := by
    intro v v'
    refine AddMonoidHom.ext fun w => ?_
    simp [β1, D.B_add_left]
  have hβ0 : β1 0 = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    simp [β1, D.B_zero_left]
  let β : (I → F) →+ (I → F) →+ ZMod p := { toFun := β1, map_zero' := hβ0, map_add' := hβ1 }
  have hβ : ∀ v w, β v w = l (D.B v w) := fun v w => rfl
  refine ⟨β, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have := hv (Pi.single (D.par i) (u * D.ε i / v i))
    rw [hβ, D.B_single] at this
    have h2 := D.hε i
    rw [show v i * (u * D.ε i / v i) / D.ε i = u by field_simp] at this
    exact hu this
  · intro v w h
    rw [hβ] at h ⊢
    rw [D.B_antisymm, map_neg, h]; exact neg_zero
  · intro v w h
    rw [hβ]; exact hker _ h

theorem card_even (hne : ∀ i, D.par i ≠ i) : Even (Fintype.card I) := by
  have h : ∑ i : I, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => D.par i) ?_ ?_ ?_ ?_
    · intro i _; exact CharTwo.add_self_eq_zero _
    · intro i _ _; exact hne i
    · intro i _; exact Finset.mem_univ _
    · intro i _; exact D.hpar i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

end HR

end CFSG.Applications.LeanEval.FiveTransitive
