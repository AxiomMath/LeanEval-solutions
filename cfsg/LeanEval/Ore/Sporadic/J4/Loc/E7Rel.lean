module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Stab

/-!
# Relations between `x7` and the stabiliser elements `y z r`

`y x = x y`, `z x = x z`, `r x = x² r`, `y² = 1`, `z³ = 1`, and `y`, `z` move `η₁`.
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.J4Schreier.NoComp CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Q Matrix

@[expose] noncomputable def yE : J := wordProd xJ yW
@[expose] noncomputable def zE : J := wordProd xJ zW
@[expose] noncomputable def rE : J := wordProd xJ rW

theorem yW_letters : ∀ ℓ ∈ yW, ℓ ∈ letters := by decide +kernel
theorem zW_letters : ∀ ℓ ∈ zW, ℓ ∈ letters := by decide +kernel
theorem rW_letters : ∀ ℓ ∈ rW, ℓ ∈ letters := by decide +kernel

theorem yE_mem : yE ∈ Hj := wordProd_mem_Hj yW_letters
theorem zE_mem : zE ∈ Hj := wordProd_mem_Hj zW_letters
theorem rE_mem : rE ∈ Hj := wordProd_mem_Hj rW_letters

theorem yE_comm : yE * x7 = x7 * yE := by
  unfold yE x7
  rw [← wordProd_append', ← wordProd_append']
  exact wordProd_eq_of_enc (Nat.eq_of_beq_eq_true (by quickRfl))

theorem zE_comm : zE * x7 = x7 * zE := by
  unfold zE x7
  rw [← wordProd_append', ← wordProd_append']
  exact wordProd_eq_of_enc (Nat.eq_of_beq_eq_true (by quickRfl))

theorem rE_conj : rE * x7 = x7 * x7 * rE := by
  unfold rE x7
  rw [← wordProd_append', ← wordProd_append', ← wordProd_append']
  exact wordProd_eq_of_enc (Nat.eq_of_beq_eq_true (by quickRfl))

theorem yE_sq : yE * yE = 1 := by
  have : wordProd xJ (yW ++ yW) = wordProd xJ [] := wordProd_eq_of_enc (Nat.eq_of_beq_eq_true (by quickRfl))
  rwa [wordProd_append'] at this

theorem zE_cube : zE * zE * zE = 1 := by
  have : wordProd xJ (zW ++ zW ++ zW) = wordProd xJ [] := wordProd_eq_of_enc (Nat.eq_of_beq_eq_true (by quickRfl))
  rwa [wordProd_append', wordProd_append'] at this

theorem not_comm_eta {w : List Int} (hw : ∀ ℓ ∈ w, ℓ ∈ letters) (h1 : w.foldr act 1 < 2048)
    (h2 : w.foldr act 1 ≠ 1) :
    ¬ (wordProd xJ w * eta uJ 11 1 = eta uJ 11 1 * wordProd xJ w) := by
  intro hc
  have e := wordElt_conj KernelJ4Q.matFacts w hw 1
  have e2 : wordProd xJ w * eta uJ 11 1 * (wordProd xJ w)⁻¹ = eta uJ 11 1 := by
    rw [hc]; group
  rw [e2] at e
  exact h2 (eta_inj KernelJ4Q.matFacts 1 (by norm_num) _ h1 e).symm

theorem yE_move : ¬ (yE * eta uJ 11 1 = eta uJ 11 1 * yE) :=
  not_comm_eta yW_letters (by decide +kernel) (by decide +kernel)

theorem zE_move : ¬ (zE * eta uJ 11 1 = eta uJ 11 1 * zE) :=
  not_comm_eta zW_letters (by decide +kernel) (by decide +kernel)

end CertificateChecks.KernelJ4Count
