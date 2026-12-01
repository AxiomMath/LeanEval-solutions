module

public import LeanEval.Ore.Sporadic.HN5b.OStab2
public import LeanEval.Ore.Sporadic.HN5b.KpCard

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native Matrix CFSG.KC.Benes

theorem omegaData_α : omegaData.α = benesPerm 21 Om.NA0 := rfl
theorem omegaData_β : omegaData.β = benesPerm 21 Om.NB0 := rfl

theorem step_gen {V : Type*} [MulAction JH V] (a g : JH) (v w x : V) (hg : g • v = w) (h : a • w = x) :
    (a * g) • v = x := by rw [mul_smul, hg, h]

theorem omega_P0 : ∃ g : JH, g • omegaData.key 0 = omegaData.key 0 := ⟨1, one_smul _ _⟩

theorem omega_stepA (i : ℕ) (hi : i < 1539000) (h : ∃ g : JH, g • omegaData.key 0 = omegaData.key i) :
    ∃ g : JH, g • omegaData.key 0 = omegaData.key (benesPerm 21 Om.NA0 i) := by
  obtain ⟨g, hg⟩ := h
  rw [← omegaData_α]
  exact ⟨aJ * g, step_gen aJ g _ _ _ hg (omegaData.key_α i hi)⟩

theorem omega_stepB (i : ℕ) (hi : i < 1539000) (h : ∃ g : JH, g • omegaData.key 0 = omegaData.key i) :
    ∃ g : JH, g • omegaData.key 0 = omegaData.key (benesPerm 21 Om.NB0 i) := by
  obtain ⟨g, hg⟩ := h
  rw [← omegaData_β]
  exact ⟨bJ * g, step_gen bJ g _ _ _ hg (omegaData.key_β i hi)⟩

theorem omega_reach (i : ℕ) (hi : i < 1539000) : ∃ g : JH, g • omegaData.key 0 = omegaData.key i :=
  Om.orbFacts.reach (fun i => ∃ g : JH, g • omegaData.key 0 = omegaData.key i) omega_P0
    omega_stepA omega_stepB i hi

theorem omega_trans : MulAction.IsPretransitive JH (Fin 1539000) := by
  rw [MulAction.isPretransitive_iff_base lane0]
  intro i
  exact omegaData.exists_act_zero closure_JH (by decide) omega_reach i

theorem card_stab : Nat.card (MulAction.stabilizer JH lane0) = 177408000 := by
  haveI := omega_trans
  haveI : Finite JH := Nat.finite_of_card_ne_zero (by rw [card_JH]; norm_num)
  have h := Subgroup.card_mul_index (MulAction.stabilizer JH lane0)
  have e : (MulAction.orbit JH lane0).ncard = 1539000 := by
    rw [MulAction.orbit_eq_univ JH lane0, Set.ncard_univ]
    simp
  rw [MulAction.index_stabilizer, e, card_JH] at h
  refine Nat.eq_of_mul_eq_mul_right (show 0 < 1539000 by norm_num) ?_
  rw [h]

theorem Kp_eq_stab : Kp = MulAction.stabilizer JH lane0 := by
  haveI : Finite JH := Nat.finite_of_card_ne_zero (by rw [card_JH]; norm_num)
  refine Subgroup.eq_of_le_of_card_ge Kp_le_stab ?_
  rw [card_stab]
  exact Kp_card_ge

end HN5b
