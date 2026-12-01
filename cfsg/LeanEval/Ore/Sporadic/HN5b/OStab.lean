module

public import LeanEval.Ore.Sporadic.HN5b.OOmega
public import LeanEval.Ore.Sporadic.HN5b.KSide
public import CFSG.Sporadic.HNSchreier.Order

/-! `Ω₂` as a transitive `JH`-set; the stabiliser of lane `0` is `Kp`. -/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native Matrix CFSG.KC.Benes

/-- the `JH`-set structure on the `1539000` lanes -/
noncomputable instance omegaAct : MulAction JH (Fin 1539000) := omegaData.mulAction closure_JH


theorem omega_smul_def (g : JH) (i : Fin 1539000) : g • i = omegaData.act closure_JH g i := rfl

theorem omega_smul_key (g : JH) (i : Fin 1539000) : omegaData.key (g • i : Fin 1539000) = g • omegaData.key i :=
  omegaData.key_act closure_JH g i

theorem omega_aJ (i : Fin 1539000) : ((aJ • i : Fin 1539000) : ℕ) = benesPerm 21 Om.NA0 i :=
  omegaData.act_a closure_JH i

theorem omega_bJ (i : Fin 1539000) : ((bJ • i : Fin 1539000) : ℕ) = benesPerm 21 Om.NB0 i :=
  omegaData.act_b closure_JH i

theorem omega_aJ_inv (i : Fin 1539000) : ((aJ⁻¹ • i : Fin 1539000) : ℕ) = benesInv 21 Om.NA0 i := by
  have h := omega_aJ (aJ⁻¹ • i)
  rw [smul_inv_smul] at h
  have := benesInv_benesPerm Om.good_NA.2.1 ((aJ⁻¹ • i : Fin 1539000) : ℕ)
  rw [← h] at this
  exact this.symm

theorem omega_bJ_inv (i : Fin 1539000) : ((bJ⁻¹ • i : Fin 1539000) : ℕ) = benesInv 21 Om.NB0 i := by
  have h := omega_bJ (bJ⁻¹ • i)
  rw [smul_inv_smul] at h
  have := benesInv_benesPerm Om.good_NB.2.1 ((bJ⁻¹ • i : Fin 1539000) : ℕ)
  rw [← h] at this
  exact this.symm

/-- one lane step for the letter `l` -/
@[expose] noncomputable def laneStep (l i : ℕ) : ℕ :=
  if l = 0 then benesPerm 21 Om.NA0 i else if l = 1 then benesInv 21 Om.NA0 i
  else if l = 2 then benesPerm 21 Om.NB0 i else benesInv 21 Om.NB0 i

/-- the lane of a word applied to the lane `i` (rightmost letter first) -/
@[expose] noncomputable def laneWord (w : List ℕ) (i : ℕ) : ℕ := w.foldr laneStep i

theorem letter_lane {l : ℕ} (hl : l < 4) (i : Fin 1539000) :
    ((letterJ l • i : Fin 1539000) : ℕ) = laneStep l i := by
  interval_cases l
  · exact omega_aJ i
  · exact omega_aJ_inv i
  · exact omega_bJ i
  · exact omega_bJ_inv i

theorem ev_lane (w : List ℕ) (hw : ∀ l ∈ w, l < 4) (i : Fin 1539000) :
    ((ev w • i : Fin 1539000) : ℕ) = laneWord w i := by
  induction w with
  | nil => simp [ev, laneWord]
  | cons l w ih =>
    have hl := hw l (by simp)
    have h1 : ev (l :: w) = letterJ l * ev w := by simp [ev]
    rw [h1, mul_smul, letter_lane hl, laneWord, List.foldr_cons, ← laneWord, ← ih (fun x hx => hw x (by simp [hx]))]

end HN5b
