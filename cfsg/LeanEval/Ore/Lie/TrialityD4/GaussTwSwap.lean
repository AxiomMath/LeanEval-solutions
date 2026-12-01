module

public import LeanEval.Ore.Lie.TrialityD4.GaussTw
public import LeanEval.Ore.Lie.GaussAbstract.Swap
public import LeanEval.Ore.Lie.TrialityD4.GaussTwCore10

/-!
# ³D₄ Gauss step with the pivot order reversed: `q ≥ 4`

In the order of `d4tCore` (long root `α₂ ∈ F_q` first) the `j = 0` step must avoid
`{b⁻¹} ∪ roots(P) ∪ B` with `deg P ≤ 2`, `|B| ≤ 1`, i.e. needs `4 < q`; at `q = 4` this fails for real
(`b = 1, c = 0, ε = a` with `F_4 = {0, 1, a, a²}`: `P` has the roots `0, a`, and the dirt root
`-bk/d` can be `a²`).  Pivoting on the short orbit (`F_{q³}`) first, the long-root step comes last,
with an empty dirt sum, and needs only `3 < q`.  The short step has to keep the `α₂`-coordinate
nonzero; that coordinate is `∑_{S ⊆ {α₁,α₃,α₄}} ± d_S ∏_{i ∈ S} w_i` with
`(w₁, w₃, w₄) = (w, w^q, w^{q²})` and constant term `bk ≠ 0`, of degree `≤ 1 + q + q²` in `w`
(`core10`), and `3 + 1 + q + q² < q³` for `q ≥ 3`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

instance instFieldApar2 (σ : K →+* K) (j : Fin 2) : Field (Apar σ j) := instFieldApar σ j

instance instFieldAparRev (σ : K →+* K) (j : Fin 2) : Field (Apar σ (Fin.rev j)) :=
  instFieldApar σ (Fin.rev j)

/-- avoidance counts of the reversed core: `(0,1)` = move the short orbit, read the long coordinate. -/
@[expose] def badD4sw (σ : K →+* K) : Fin 2 → Fin 2 → ℕ :=
  fun j k => if j.val = 0 ∧ k.val = 1 then
    2 * (1 + Nat.card (fixedField σ) + Nat.card (fixedField σ) ^ 2) else Nat.card (Apar σ (Fin.rev j))

/-- the reversed core: `j = 0` is the short orbit (`F_{q³}`), `j = 1` the long root (`F_q`). -/
abbrev d4tCoreSw : GaussCore (twistedGroup σ) 2 (fun j => Apar σ (Fin.rev j)) :=
  (d4tCore hσ (badD4 σ)).swap2 (badD4sw σ)

/-- **Item I2 for the reversed core.** -/
theorem d4t_dirt_sw (hfrob : ∀ c : K, σ c = c ^ Nat.card (fixedField σ))
    (hq : 4 ≤ Nat.card (fixedField σ)) (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) :
    DirtProp (d4tCoreSw hσ) := by
  refine dirt_of_core _ ?_
  intro j k hkj U b bk hb hbk hne
  rcases j with ⟨_ | _ | n, hj⟩ <;> rcases k with ⟨_ | _ | m, hk⟩
  all_goals first
    | exact absurd rfl hkj
    | (exfalso; omega)
    | skip
  · -- (0,1): pivot on the short orbit, read the long coordinate
    set D := d4tCoreSw hσ with hD
    set C := d4tCore hσ (badD4 σ) with hC
    obtain ⟨q0, hq0, hU⟩ := hb
    have hq0' : q0 ∈ C.Rad ⟨1, by decide⟩ := hq0
    have hUq : U * D.x ⟨0, hj⟩ (-b) = q0 := by
      rw [hU, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
    obtain ⟨c0, hc0⟩ := GaussCore.Coord.exists (C := D) (k := ⟨0 + 1, hk⟩) (D.rad_le_pos _ hq0)
    have hU1 : D.Coord ⟨0 + 1, hk⟩ U c0 := by
      rw [hU]; exact GaussCore.Coord.mul_x (C := D) (Fin.ne_of_val_ne (by omega)) hc0 b
    have e1 := coordT_E hσ ⟨0, by decide⟩ (show C.Coord ⟨0, by decide⟩ q0 c0 from hc0)
    have e2 := coordT_E hσ ⟨0, by decide⟩ (show C.Coord ⟨0, by decide⟩ U c0 from hU1)
    have e3 := coordT_E hσ ⟨0, by decide⟩ (show C.Coord ⟨0, by decide⟩ U bk from hbk)
    have hne' : (show fixedField σ from bk) ≠ 0 := hne
    have hEq : Ecoordt ⟨0, by decide⟩ q0 ≠ 0 := by
      rw [e1, ← e2, e3]
      change ((show fixedField σ from bk : fixedField σ) : K) ≠ 0
      exact_mod_cast hne'
    obtain ⟨B, hBc, hB⟩ := core10 hσ hfrob hq hcard hEq
    refine ⟨B, ?_, fun w hw c hc => ?_⟩
    · change B.card ≤ (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then
        2 * (1 + Nat.card (fixedField σ) + Nat.card (fixedField σ) ^ 2) else Nat.card K)
      simpa using hBc
    · rw [hUq] at hc
      have hc' : C.Coord ⟨0, by decide⟩
          (yy hσ ⟨1, by decide⟩ (-w) * q0 * yy hσ ⟨1, by decide⟩ w) c := hc
      have := coordT_E hσ ⟨0, by decide⟩ hc'
      intro hc0'
      refine hB w hw (this.trans ?_)
      rw [hc0']
      rfl
  · -- (1,0): never used by the iteration
    haveI : Fintype (fixedField σ) := Fintype.ofFinite _
    refine ⟨(Finset.univ : Finset (fixedField σ)), ?_,
      fun w hw => absurd (Finset.mem_univ (show fixedField σ from w)) hw⟩
    change (Finset.univ : Finset (fixedField σ)).card ≤ (if (1 : ℕ) = 0 ∧ (0 : ℕ) = 1 then
      2 * (1 + Nat.card (fixedField σ) + Nat.card (fixedField σ) ^ 2) else Nat.card (fixedField σ))
    rw [if_neg (by simp), Finset.card_univ, ← Nat.card_eq_fintype_card]

theorem d4t_hK_sw (hq : q0D4 ≤ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) :
    ∀ j : Fin 2, 3 + ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => j.val < k.val),
      (d4tCoreSw hσ).bad j k < Nat.card (Apar σ (Fin.rev j)) := by
  intro j
  have hq0 : 4 ≤ Nat.card (fixedField σ) := hq
  have c0 : (Finset.univ.filter (fun k : Fin 2 => (0 : ℕ) < k.val)) = {1} := by decide
  have c1 : (Finset.univ.filter (fun k : Fin 2 => (1 : ℕ) < k.val)) = ∅ := by decide
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero]
    rw [c0, Finset.sum_singleton]
    change 3 + (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then
      2 * (1 + Nat.card (fixedField σ) + Nat.card (fixedField σ) ^ 2) else 0) < Nat.card K
    rw [if_pos ⟨rfl, rfl⟩, hcard]
    set m := Nat.card (fixedField σ)
    nlinarith [Nat.mul_le_mul hq0 hq0]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one]
    rw [c1, Finset.sum_empty]
    change 3 < Nat.card (fixedField σ)
    omega

include hσ in
/-- **Gauss step on `twistedGroup σ` for `q ≥ 4`** (reversed pivot order). -/
theorem d4t_gauss_twisted_sw (hq : q0D4 ≤ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3)
    (hfrob : ∀ c : K, σ c = c ^ Nat.card (fixedField σ)) (g : twistedGroup σ)
    (hg : g ∉ Subgroup.center (twistedGroup σ)) :
    ∃ kk : twistedGroup σ, ∃ V' U' : twistedGroup σ, V' ∈ Neg ∧ U' ∈ Pos ∧ kk * g * kk⁻¹ = V' * U' := by
  obtain ⟨kk, -, V, T, U, he, hI⟩ := d4t_inv0 hσ hq hfrob hcard g hg
  have : ∀ j : Fin 2, Finite (Apar σ (Fin.rev j)) := fun j => by
    fin_cases j
    · exact (inferInstance : Finite K)
    · exact (inferInstance : Finite (fixedField σ))
  obtain ⟨kk2, -, V', U', hV', hU', he2⟩ := iterate (D := d4tCoreSw hσ) (d4t_dirt_sw hσ hfrob (by have := hq; unfold q0D4 at this; omega) hcard)
    (d4t_hK_sw hσ hq hcard) 2 0 (by simp) V T U (GaussCore.inv0_swap2 _ _ hI)
  exact ⟨kk2 * kk, V', U', hV', hU', by rw [← he2, ← he]; group⟩

end CFSG.LeanEval.Ore.TrialityD4Core
