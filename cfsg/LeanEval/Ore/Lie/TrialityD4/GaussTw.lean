module

public import LeanEval.Ore.Lie.TrialityD4.Inst
public import LeanEval.Ore.Lie.TrialityD4.GaussTwDirt
public import LeanEval.Ore.Lie.TrialityD4.GaussTwInv0
public import LeanEval.Ore.Lie.TrialityD4.GaussTwBigCell

/-!
# ³D₄ Gauss step on the Steinberg twisted group: assembly from items I2, I3

* `badD4`: the avoidance counts (placeholder constant, to be replaced by item I2's sharp numbers).
* `d4t_dirt` (I2, sorried): `DirtProp (d4tCore hσ (badD4 σ))` for `|F_q| ≥ q₀`.
* `d4t_inv0` (I3, sorried): every element is conjugate to a state `V·T·U` satisfying `Inv 0`, i.e.
  `V ∈ U⁻`, `T ∈ Hge 0 = Tor`, `U ∈ U⁺`, both simple coordinates of `U` nonzero.
* `d4t_gauss_twisted` (proved from the above and `GaussAbstract.iterate`): every element of
  `twistedGroup σ` is conjugate to `V'·U'`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- avoidance counts: the only nontrivial pair is `(j,k) = (0,1)` (move the long root `α₂ ∈ F_q`,
read the coordinate of the short orbit), where the dirt polynomial has degree `≤ 1`.  For the pair
`(1,0)` we take the trivial bound `|F_{q³}|` (it is never used by the iteration). -/
@[expose] def badD4 (σ : K →+* K) : Fin (Tag.rank .G2) → Fin (Tag.rank .G2) → ℕ :=
  fun j k => if j.val = 0 ∧ k.val = 1 then 1 else Nat.card (Apar σ j)

/-- threshold on `|F_q|`: `3 < q` for the long-root step done last (`GaussTwSwap.lean`); the
order of `d4tCore` (long root first, `3 + 1 < q`) needs `5 ≤ q`, see `d4t_hK` -/
@[expose] def q0D4 : ℕ := 4

/-- **Item I2.** -/
theorem d4t_dirt (hq : q0D4 ≤ Nat.card (fixedField σ)) : DirtProp (d4tCore hσ (badD4 σ)) := by
  refine dirt_of_core _ ?_
  intro j k hkj U b bk hb hbk hne
  rcases j with ⟨_ | _ | n, hj⟩ <;> rcases k with ⟨_ | _ | m, hk⟩
  all_goals first
    | exact absurd rfl hkj
    | (exfalso; have : Tag.rank .G2 = 2 := rfl; omega)
    | skip
  · -- (0,1)
    set D := d4tCore hσ (badD4 σ) with hD
    have hk1 : (⟨1, by decide⟩ : Fin (Tag.rank .G2)) ≠ ⟨0, by decide⟩ := by decide
    obtain ⟨q0, hq0, hU⟩ := hb
    have hUq : U * D.x ⟨0, by decide⟩ (-b) = q0 := by
      rw [hU, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
    obtain ⟨c0, hc0⟩ := GaussCore.Coord.exists (C := D) (k := ⟨1, by decide⟩) (D.rad_le_pos _ hq0)
    have e1 := coordT_E hσ ⟨1, by decide⟩ hc0
    have hU1 : D.Coord ⟨1, by decide⟩ U c0 := by
      rw [hU]; exact GaussCore.Coord.mul_x (C := D) hk1.symm hc0 b
    have e2 := coordT_E hσ ⟨1, by decide⟩ hU1
    have e3 := coordT_E hσ ⟨1, by decide⟩ hbk
    have hEq : Ecoordt ⟨1, by decide⟩ q0 = bk := by
      have : c0 = bk := by
        have h1 := e2.symm.trans e3
        exact h1
      rw [e1, this]; rfl
    obtain ⟨B, hBc, hB⟩ := core01 hσ q0 hne hEq
    refine ⟨B, ?_, fun w hw c hc => ?_⟩
    · change B.card ≤ (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then 1 else Nat.card (Apar σ ⟨0, by decide⟩))
      simpa using hBc
    · rw [hUq] at hc
      have := coordT_E hσ ⟨1, by decide⟩ hc
      intro hc0'
      refine hB w hw (this.trans ?_)
      rw [hc0']
      rfl
  · -- (1,0)
    haveI : Fintype (Apar σ ⟨1, by decide⟩) := Fintype.ofFinite _
    refine ⟨Finset.univ, ?_, fun w hw => absurd (Finset.mem_univ w) hw⟩
    change Finset.univ.card ≤ (if (1 : ℕ) = 0 ∧ (0 : ℕ) = 1 then 1 else Nat.card (Apar σ ⟨1, by decide⟩))
    simp [Finset.card_univ, Nat.card_eq_fintype_card]

/-- **Item I3.** (non-central `g`; for central `g` the state `Inv 0` is impossible.) Conjugation into the big-cell state with both simple coordinates nonzero. -/
theorem tor_le_hge0 : Tor hσ ≤ Hge hσ 0 := by
  refine iSup_le fun j => ?_
  exact le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .G2)) (_ : 0 ≤ l.val) =>
    Subgroup.closure (Set.range (tt hσ l))) j (Nat.zero_le _) le_rfl

theorem d4t_inv0 (hq : q0D4 ≤ Nat.card (fixedField σ)) (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) (g : twistedGroup σ)
    (hg : g ∉ Subgroup.center (twistedGroup σ)) :
    ∃ kk ∈ (d4tCore hσ (badD4 σ)).Adj, ∃ V T U : twistedGroup σ,
      kk * g * kk⁻¹ = V * T * U ∧ Inv (d4tCore hσ (badD4 σ)) 0 V T U := by
  obtain ⟨k1, V1, T1, U1, e1, hV1, hT1, hU1⟩ := d4t_bigcell hσ hq g
  have hnc : V1 * T1 * U1 ∉ Subgroup.center (twistedGroup σ) := by
    rw [← e1]
    intro h
    apply hg
    have := Subgroup.Normal.conj_mem (inferInstance : (Subgroup.center (twistedGroup σ)).Normal) _ h k1⁻¹
    simpa [mul_assoc] using this
  obtain ⟨k2, V2, T2, U2, k, e2, hV2, hT2, hU2, b, hb, hC⟩ := d4t_base hσ hq hFr hcard hV1 hT1 hU1 hnc
  obtain ⟨k3, V3, T3, U3, e3, hV3, hT3, hU3, hall⟩ := d4t_prop hσ hq hFr hcard hV2 hT2 hU2 hb hC
  refine ⟨k3 * k2 * k1, Subgroup.mem_top _, V3, T3, U3, ?_, hV3, tor_le_hge0 hσ hT3, hU3,
    fun k' _ => hall k'⟩
  rw [← e3, ← e2, ← e1]; group

theorem d4t_hK (hq : 5 ≤ Nat.card (fixedField σ)) (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) :
    ∀ j : Fin (Tag.rank .G2), 3 + ∑ k ∈ Finset.univ.filter (fun k : Fin (Tag.rank .G2) => j.val < k.val),
      (d4tCore hσ (badD4 σ)).bad j k < Nat.card (Apar σ j) := by
  intro j
  have hq0 : 5 ≤ Nat.card (fixedField σ) := hq
  have c0 : (Finset.univ.filter (fun k : Fin (Tag.rank .G2) => (0 : ℕ) < k.val)) = {⟨1, by decide⟩} := by
    decide +kernel
  have c1 : (Finset.univ.filter (fun k : Fin (Tag.rank .G2) => (1 : ℕ) < k.val)) = ∅ := by
    decide +kernel
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero]
    rw [c0, Finset.sum_singleton]
    have : (d4tCore hσ (badD4 σ)).bad ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
      change (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then 1 else Nat.card (Apar σ ⟨0, by decide⟩)) = 1
      simp
    change 3 + (d4tCore hσ (badD4 σ)).bad ⟨0, by decide⟩ ⟨1, by decide⟩ < Nat.card (fixedField σ)
    omega
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one]
    rw [c1, Finset.sum_empty]
    change _ < Nat.card K
    rw [hcard]
    have : 5 ^ 3 ≤ Nat.card (fixedField σ) ^ 3 := Nat.pow_le_pow_left hq0 3
    omega

include hσ in
/-- **Gauss step on `twistedGroup σ`** (from I2 and I3 and the abstract iteration). -/
theorem d4t_gauss_twisted (hq : 5 ≤ Nat.card (fixedField σ))
    (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) (g : twistedGroup σ)
    (hg : g ∉ Subgroup.center (twistedGroup σ)) :
    ∃ kk : twistedGroup σ, ∃ V' U' : twistedGroup σ, V' ∈ Neg ∧ U' ∈ Pos ∧ kk * g * kk⁻¹ = V' * U' := by
  have hq4 : q0D4 ≤ Nat.card (fixedField σ) := by unfold q0D4; omega
  obtain ⟨kk, -, V, T, U, he, hI⟩ := d4t_inv0 hσ hq4 hFr hcard g hg
  obtain ⟨kk2, -, V', U', hV', hU', he2⟩ := iterate (D := d4tCore hσ (badD4 σ)) (d4t_dirt hσ hq4)
    (d4t_hK hσ hq hcard) (Tag.rank .G2) 0 (by simp) V T U hI
  exact ⟨kk2 * kk, V', U', hV', hU', by rw [← he2, ← he]; group⟩

end CFSG.LeanEval.Ore.TrialityD4Core
