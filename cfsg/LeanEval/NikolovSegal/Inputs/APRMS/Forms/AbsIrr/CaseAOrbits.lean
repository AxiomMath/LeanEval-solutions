module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.CaseA

/-!
# Absolutely irreducible subgroups: case A assembly (node 6)

`caseA_orbits` (from nodes 1–5): the absolutely irreducible subgroups whose image modulo scalars
is elementary abelian fall into `≤ q^{c n}` `GL`-classes.  Used by `abs3_orbits`
(`AbsIrrDeep.lean`).  Split off from `Assembly.lean` so that the main closure does not
import the case-B route.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

lemma mul_sq_le_pow {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : q * n ^ 2 ≤ q ^ (3 * n) := by
  have h1 : q ≤ q ^ n := Nat.le_self_pow (by omega) q
  have h2 : n < q ^ n := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq n)
  calc q * n ^ 2 ≤ q ^ n * (q ^ n * q ^ n) := by
        rw [sq]; exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2.le h2.le)
    _ = q ^ (3 * n) := by rw [← pow_add, ← pow_add]; congr 1; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- A characteristically simple image forces `ι` to be nonempty. -/
theorem nonempty_of_charSimple {H : Subgroup (GL ι F)} (h : IsCharSimpleModScalars H) :
    Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  haveI hsub : Subsingleton (GL ι F) :=
    ⟨fun a b => Units.ext (Matrix.ext fun i => isEmptyElim i)⟩
  apply h.1
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨y, -, rfl⟩ := hx
  rw [Subsingleton.elim y 1, map_one]

/-- **Case A** (node 6): the absolutely irreducible subgroups whose image modulo scalars is
elementary abelian fall into `≤ q^{c n}` classes. -/
theorem caseA_orbits : ∃ c : ℕ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (F : Type) [Field F] [Fintype F],
      SubgroupOrbitBound (⊤ : Subgroup (GL ι F))
        {H | IsIrred H ∧ IsScalarCommutant H ∧ ModScalarsElemAb H}
        (Fintype.card F ^ (c * Fintype.card ι)) := by
  classical
  obtain ⟨c5, h5⟩ := isoTypes_centralElemAb
  refine ⟨c5 + 3, fun ι _ _ _ F _ _ => ?_⟩
  obtain ⟨𝒢, h𝒢, hcov⟩ := h5 ι F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  set q := Fintype.card F
  set n := Fintype.card ι
  set 𝒢' : Set (Subgroup (GL ι F)) := {G ∈ 𝒢 | Nat.card G ≤ q * n ^ 2} with h𝒢'
  have key := SubgroupOrbitBound.biUnion (G := ⊤) 𝒢'
    (fun G => {H : Subgroup (GL ι F) | IsIrred H ∧ IsScalarCommutant H ∧ Nonempty (H ≃* G)})
    (q * n ^ 2) (fun G hG => by
      exact (orbits_iso_le_card (ι := ι) (F := F) G).mono le_rfl subset_rfl hG.2)
  refine key.mono le_rfl ?_ ?_
  · intro H ⟨hI, hS, hA⟩
    obtain ⟨hcyc, hcard, hce⟩ := caseA_structure H hI hS hA
    have hspan := absIrr_span_top H hI hS
    have hidx := index_center_le H hspan hce.1
    obtain ⟨G, hG, ⟨e⟩⟩ := hcov H hcyc hcard hce hidx
    simp only [Set.mem_iUnion]
    refine ⟨G, ⟨hG, ?_⟩, hI, hS, ⟨e⟩⟩
    rw [← Nat.card_congr e.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center H), mul_comm]
    exact Nat.mul_le_mul hcard hidx
  · have hle : Nat.card 𝒢' ≤ Nat.card 𝒢 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard (fun G hG => hG.1) (Set.toFinite _)
    calc Nat.card 𝒢' * (q * n ^ 2) ≤ q ^ (c5 * n) * q ^ (3 * n) :=
          Nat.mul_le_mul (hle.trans h𝒢) (mul_sq_le_pow hq hn)
      _ = q ^ ((c5 + 3) * n) := by rw [← pow_add]; congr 1; ring

end NikolovSegal.MS.Forms.AbsIrr
