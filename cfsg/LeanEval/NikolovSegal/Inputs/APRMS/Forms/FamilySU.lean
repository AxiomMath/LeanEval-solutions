module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySUAut
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySULarge
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Assembly
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilyAsmAux
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySUBasic
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrrDeep
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit1
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2a
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2b
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2c

/-! # Forms families: natural schemes for `PSU_n(q)`, `n ≥ 5` -/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

theorem statedSU_formFamilyData (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    [Fintype K] (hK : Fintype.card K = (p ^ f) ^ 2) (hf : 1 ≤ f) (hn : 3 ≤ n)
    (hq : ¬ (n = 3 ∧ p ^ f = 2)) :
    FormFamilyData (StatedSU n (p ^ f) K) (suNorm n p f K) (frobInvol K p f) 1 (suForm n p f K) := by
  have hf' : 1 ≤ f := hf
  have hle := statedSU_le_isomGL n p f K hK
  have hsc := statedSU_scalarComm n p f K hK hf hn
  have hnd := suForm_nondeg n p f K hK
  have hh := suForm_herm n p f K hK
  refine ⟨hh, hnd, hle, statedSU_irred n p f K hK hf hn, hsc,
    statedSU_autSemilinear n hK hf hn hq, ?_,
    fun g hg => semiNormalizes_refl_of_mem_normalizer hg⟩
  exact fun A φ hA => semiSim_of_scalarComm hh hnd hle hsc A φ hA

/-- **Natural schemes for `PSU_n(q)`**, `n ≥ 5`, with `≤ |K|^(c n)` orbits. -/
theorem statedSU_hasScheme (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (n p f : ℕ) (K : Type) [Field K] [Fact p.Prime] [CharP K p] [Fintype K],
      Fintype.card K = (p ^ f) ^ 2 → 1 ≤ f → 5 ≤ n →
      IsSimpleGroup (StatedProj (StatedSU n (p ^ f) K)) →
      HasScheme {L : Subgroup (StatedProj (StatedSU n (p ^ f) K)) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ (c * n)) := by
  obtain ⟨c, hc⟩ := hasScheme_forms_sesq hCFSG
  refine ⟨c, fun n p f K _ _ _ _ hK hf hn hsimple => ?_⟩
  have hq : ¬ (n = 3 ∧ p ^ f = 2) := by omega
  have hF := statedSU_formFamilyData n p f K hK hf (by omega) hq
  have hS := statedSU_largeSimple n p f K hK hf hn hsimple
  have h := hc (Fin n) K (StatedSU n (p ^ f) K) (frobInvol K p f) 1 (suForm n p f K) hF hS
    (suForm_herm' n p f K hK hf) (fun g hg => suNorm_of_isSimilitude n p f K hK g hg)
    (statedSU_det n p f K hK) (by simp; omega) ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using h

end NikolovSegal.MS.Forms
