module

public import LeanEval.Ore.Sporadic.B.P5A.HS2U1
public import LeanEval.Ore.Sporadic.B.P5A.HS2Cert

/-!
# The outer class cover of `hs100R`, stated for the word representatives
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native CFSG.KC.BfsPin

theorem hs100A_mem_P : hs100A ∈ hs100P := by
  unfold hs100P
  exact Subgroup.subset_closure (Set.mem_insert _ _)

theorem hs100B_mem_P : hs100B ∈ hs100P := by
  unfold hs100P
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem hs100A_ne_one : hs100A ≠ 1 := by
  intro h
  have hb : Nat.beq (HP.F 0) (pidn 100 7) = false := by decide +kernel
  have r : Rep 100 (unpack 100 7 (HP.F 0)) 1 := by
    have := rep_pperm permB_HA
    rwa [← hs100A_eq, h] at this
  have e := (eqA_iff r hidP).2 rfl
  rw [eqA_PP (pp_of_permB hsz100 permB_HA) (PP.id hsz100), hb] at e
  exact Bool.noConfusion e

/-- **The outer class cover of `hs100R`, for the word representatives.** -/
theorem hs100R_outer_cert_words : ∃ rW : Fin 8 → hs100R,
    (∀ k, (rW k : Equiv.Perm (Fin 100)) = evalW hs100A hs100B u1 (vWords.getD k [])) ∧
    (∀ k, (rW k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
    (∀ k, orderOf (rW k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
    ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = rW k ^ n := by
  obtain ⟨h1, h2, h3⟩ := hs100R_outer_cert_explicit_final
  exact ⟨repRfin, repRfin_word, h1, h2, h3⟩

end CFSG.LeanEval.Ore.P5A
