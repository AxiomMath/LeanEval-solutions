module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkLab0
public import LeanEval.Ore.Sporadic.Fi24Big.BulkGather
public import LeanEval.Ore.Sporadic.Fi24Big.Cls

/-!
# Fi24' bulk evaluation, (a)(2): the label rows as bitsets

`lab0Bits a` is the set `{u | labS u 0 = a}` (corpus coordinates), and `labRowBits h a` its translate by
the group element `wordElt h`, obtained with `gatherW`: `{w | labS w (evW h 0) = a}`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem labS_comm (p q : ℕ) : labS p q = labS q p := by
  unfold labS
  have e1 : (if p = q then 1 else 0) = (if q = p then 1 else 0) := by
    by_cases h : p = q
    · simp [h]
    · simp [h, Ne.symm h]
  have e2 : (if cl p * cl q = cl q * cl p then 1 else 0) =
      (if cl q * cl p = cl p * cl q then 1 else 0) := by
    by_cases h : cl p * cl q = cl q * cl p
    · rw [if_pos h, if_pos h.symm]
    · have h' : ¬ cl q * cl p = cl p * cl q := fun h2 => h h2.symm
      rw [if_neg h, if_neg h']
  rw [e1, e2]

theorem inO1B_iff (r : ℕ) : inO1B r = true ↔ fi24T.inO1 r := by
  unfold inO1B Fi24Tables.inO1
  have e1 : fi24T.pos 1 r = POSf 1 r := rfl
  have e2 : fi24T.cnt 1 = 275264 := by decide
  rw [e1, e2]
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  have hc : cntF 1 = 275264 := rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (fi24T_PT 1 (by norm_num) (POSf 1 r) (by omega)).trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ((fi24T_PT 1 (by norm_num) (POSf 1 r) (by omega)).symm).trans h2⟩

theorem labS_zero {u : ℕ} (hu : u < 306936) :
    labS u 0 = if u = 0 then 2 else if inO1B (piF u) = true then 0 else 1 := by
  have hq : piI u < 306936 := piI_lt hu
  have h := Fi24Tables.labC_eq (T := fi24T) fi24_checks (p := 0) (q := piI u) (by norm_num) hq
  have hp0 : fi24T.pos 0 0 = 0 := fi24_checks.posC 0 (by norm_num) 0 (by decide)
  have htinv : fi24T.tree.tinv 0 0 (piI u) = piI u := rfl
  unfold Fi24Tables.labC at h
  rw [hp0, htinv] at h
  have hπ : app fi24T.π⁻¹ (piI u) = u := by
    show app piP⁻¹ (piI u) = u
    rw [piP_inv, app_piP hq, piI_invol]
  have hπ0 : app fi24T.π⁻¹ 0 = 0 := Fi24Tables.piinv_zero fi24T
  unfold labR at h
  rw [hπ, hπ0, ← labS_comm] at h
  rw [← h]
  have hu0 : piI u = 0 ↔ u = 0 := by
    constructor
    · intro h0
      have := piI_invol u
      rw [h0] at this
      rw [← this]
      exact piI_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · intro h0
      rw [h0]
      exact piI_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hO : inO1B (piF u) = true ↔ fi24T.inO1 (piI u) := by rw [piF_eq]; exact inO1B_iff _
  have h00 : piI 0 = 0 := piI_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD : fi24T.D0 (piI u) = piI u ↔ piI u = 0 ∨ ¬ fi24T.inO1 (piI u) :=
    Fi24Tables.D0_eq_iff fi24_checks hq
  by_cases h0 : u = 0
  · subst h0; simp [h00] at hD; simp [h00, hD]
  · have h1 : ¬ piI u = 0 := fun h2 => h0 (hu0.1 h2)
    by_cases hb : inO1B (piF u) = true
    · have := hO.1 hb
      simp [h0, h1, hb, this, hD]
    · have : ¬ fi24T.inO1 (piI u) := fun h2 => hb (hO.2 h2)
      simp [h0, h1, hb, this, hD]

end CFSG.LeanEval.Ore.Fi24S
