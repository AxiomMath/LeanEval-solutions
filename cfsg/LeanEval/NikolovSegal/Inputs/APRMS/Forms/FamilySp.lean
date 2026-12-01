module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySpAut
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySpLarge
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Assembly
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilyAsmAux
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.FamilySpBasic
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrrDeep
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit1
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2a
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2b
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2c

/-!
# Forms families: assembly, symplectic groups `Sp_{2n}(K)` (corpus model `StatedSp n K`)

`BLUEPRINT-MSForms.md` §4.  `B = matForm J id` with `J = [[0, 1], [-1, 0]]` on `Fin n ⊕ Fin n`;
the orbit group is the linear normaliser of `Sp`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable (n : ℕ) (K : Type) [Field K]

/-- The family data of `Sp_{2n}(K)`, `n ≥ 3`. -/
theorem statedSp_formFamilyData [Fintype K] (hn : 3 ≤ n) :
    FormFamilyData (StatedSp n K) (spNorm n K) (RingHom.id K) (-1) (spForm n K) := by
  have hle : StatedSp n K ≤ isomGL (spForm n K) := (statedSp_eq_isomGL n K).le
  have hsc := statedSp_scalarComm n K (by omega)
  refine ⟨spForm_herm n K, spForm_nondeg n K, hle, statedSp_irred n K (by omega), hsc,
    statedSp_autSemilinear n K hn, ?_, fun g hg => semiNormalizes_refl_of_mem_normalizer hg⟩
  exact fun A φ hA => semiSim_of_scalarComm (spForm_herm n K) (spForm_nondeg n K) hle hsc A φ hA

/-- **Natural schemes for `PSp_{2n}(K)`**, `n ≥ 3`, with `≤ |K|^(c n)` orbits. -/
theorem statedSp_hasScheme (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ, ∀ n : ℕ,
    3 ≤ n → ∀ (K : Type) [Field K] [Fintype K], IsSimpleGroup (StatedProj (StatedSp n K)) →
      HasScheme {L : Subgroup (StatedProj (StatedSp n K)) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ (c * n)) := by
  obtain ⟨c, hc⟩ := hasScheme_forms_sesq hCFSG
  refine ⟨2 * c, fun n hn K _ _ hsimple => ?_⟩
  have hF := statedSp_formFamilyData n K hn
  have hS := statedSp_largeSimple n K hn hsimple
  have h := hc (Fin n ⊕ Fin n) K (StatedSp n K) (RingHom.id K) (-1) (spForm n K) hF hS
    (spForm_alt n K) (fun g hg => spNorm_of_isSimilitude n K g hg)
    (statedSp_det n K) (by simp; omega) ⟨Sum.inl ⟨0, by omega⟩⟩
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  refine h.mono (fun _ h => h) (le_of_eq ?_)
  congr 1
  ring

end NikolovSegal.MS.Forms
