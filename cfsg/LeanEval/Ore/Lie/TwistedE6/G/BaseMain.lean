module

public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import LeanEval.Ore.Lie.TwistedE6.G.BaseSteps
public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd3
public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd4
public import LeanEval.Ore.Lie.TwistedE6.G.BaseTor2
public import LeanEval.Ore.Lie.GaussAbstract.BaseNondeg

/-!
# ²E₆ item I3(B): the base case (assembly)

Port of ³D₄ `d4t_base_main`: the lowering loop (`U ∈ Pos`), the raising loop (`U = 1`), and the
case split on a non-degenerate index (`nondeg_fix`).  The group of ²E₆ has a nontrivial centre, so the
degenerate torus element is central (`tor_central`) and `Pos`, `Neg` inject into the adjoint image
(`pos_ker`, `neg_ker`, via `tM_one_ne`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Isogeny CFSG.ClassicalInvolution.ModelFacts
  CFSG.LeanEval.Ore.Chev

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem apar_card (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) (j : Fin (Tag.rank .F4)) :
    3 < Nat.card (Apar θ j) := by
  rcases j with ⟨_ | _ | _ | _ | n, hj⟩
  · change 3 < Nat.card k
    rw [hcard]; nlinarith
  · change 3 < Nat.card k
    rw [hcard]; nlinarith
  · change 3 < Nat.card (fixedFieldE6 θ)
    omega
  · change 3 < Nat.card (fixedFieldE6 θ)
    omega
  · have : Tag.rank .F4 = 4 := rfl
    omega

theorem yy_neg' (j) (a : Apar θ j) : yy hθ j (-a) = (yy hθ j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]

theorem xx_neg' (j) (a : Apar θ j) : xx hθ j (-a) = (xx hθ j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← xx_add, neg_add_cancel, xx_zero]

/-- Some conjugate is a cell element with a nonzero simple coordinate. -/
@[expose] def GoalT (bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ) (g : fixedGroup k θ) : Prop :=
  ∃ kk V' T' U' : fixedGroup k θ, ∃ j : Fin (Tag.rank .F4),
    kk * g * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (θ := θ) ∧ T' ∈ Tor hθ ∧ U' ∈ Pos (θ := θ) ∧
      ∃ b : Apar θ j, b ≠ 0 ∧ (e6tCore hθ bad).Coord j U' b

theorem GoalT.conj {g kk : fixedGroup k θ} (h : GoalT hθ (bad := bad) (kk * g * kk⁻¹)) :
    GoalT hθ (bad := bad) g := by
  obtain ⟨k2, V', T', U', j, e, hV, hT, hU, b, hb, hC⟩ := h
  refine ⟨k2 * kk, V', T', U', j, ?_, hV, hT, hU, b, hb, hC⟩
  rw [← e]; group

/-- Lowering loop: `U ∈ Pos`, `V ∈ Neg`, torus part `1`. -/
theorem lower_goal (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    ∀ (m : ℕ) (V U : fixedGroup k θ), V ∈ Neg (θ := θ) → U ∈ Pos (θ := θ) →
      RaisesHt m (tM U - 1) → ¬ RaisesHt (m + 1) (tM U - 1) → 1 ≤ m →
      GoalT hθ (bad := bad) (V * 1 * U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V U hV hU hA hne hm
  by_cases hex : ∃ j : Fin (Tag.rank .F4), ∃ (c : Apar θ j) (n' : fixedGroup k θ),
      n' ∈ NegRad (θ := θ) j ∧ ∃ (b : Apar θ j) (q : fixedGroup k θ), q ∈ Rad (θ := θ) j ∧
      V = yy hθ j c * n' ∧ U = q * xx hθ j b ∧ (b ≠ 0 ∨ c ≠ 0)
  · obtain ⟨j, c, n', hn', b, q, hq', hVd, hUd, hnz⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := e6tCore hθ bad) j
      (apar_card hq hcard j) (V := V) (T := 1) (U := U) (n' := n') (q := q) (c := c) (b := b)
      (Subgroup.one_mem _) hn' hVd hq' hUd 1 (fun x => by simp)
      (by
        rintro ⟨h1, h2, -⟩
        rcases hnz with h | h
        · exact h h1
        · exact h h2) hU
    refine ⟨kk, V', T', U', j, ?_, hV', hT', hU', b', hb', hC⟩
    simpa using e
  · push Not at hex
    have h0 : ∀ j, U ∈ Rad (θ := θ) j := by
      intro j
      obtain ⟨q, hq', b, hb⟩ := (e6tCore hθ bad).pos_decomp j hU
      obtain ⟨c, n', hn', hc⟩ := (e6tCore hθ bad).neg_decomp j hV
      have h := (hex j c n' hn' b q hq' hc hb).1
      rw [hb, h]
      change q * xx hθ j 0 ∈ _
      rw [xx_zero, mul_one]
      exact hq'
    have hr2 := tw_raises_two hU h0
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne hr2
    obtain ⟨j, w, hw⟩ := tw_lower_step hθ hq hFr hcard hm2 hU hA hne
    set u := yy hθ j (-w) with hu
    have hu1 : u ∈ Levi hθ j := yy_mem_levi hθ j _
    have hUr : u * U * u⁻¹ ∈ Rad (θ := θ) j := (e6tCore hθ bad).conj_rad j hu1 (h0 j)
    have hU' : u * U * u⁻¹ ∈ Pos (θ := θ) := (e6tCore hθ bad).rad_le_pos j hUr
    have hV' : u * V * u⁻¹ ∈ Neg (θ := θ) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ ((e6tCore hθ bad).y_mem_neg j _) hV)
        (inv_mem ((e6tCore hθ bad).y_mem_neg j _))
    have hinv : u⁻¹ = yy hθ j w := by rw [hu, yy_neg', inv_inv]
    have hw' : ¬ RaisesHt m (tM (u * U * u⁻¹) - 1) := by rw [hinv]; exact hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level (tw_raises_one hU') m hw'
    have hG := ih m' hm'm (u * V * u⁻¹) (u * U * u⁻¹) hV' hU' hA' hne' hm'1
    refine GoalT.conj hθ (kk := u) ?_
    have : u * (V * 1 * U) * u⁻¹ = (u * V * u⁻¹) * 1 * (u * U * u⁻¹) := by group
    rw [this]; exact hG

/-- Raising loop: `U = 1`, torus part `1`. -/
theorem raise_goal (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    ∀ (m : ℕ) (V : fixedGroup k θ), V ∈ Neg (θ := θ) →
      LowersHt m (tM V - 1) → ¬ LowersHt (m + 1) (tM V - 1) → 1 ≤ m →
      GoalT hθ (bad := bad) (V * 1 * 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV hA hne hm
  by_cases hex : ∃ j : Fin (Tag.rank .F4), ∃ (c : Apar θ j) (n' : fixedGroup k θ),
      n' ∈ NegRad (θ := θ) j ∧ V = yy hθ j c * n' ∧ c ≠ 0
  · obtain ⟨j, c, n', hn', hVd, hc⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := e6tCore hθ bad) j
      (apar_card hq hcard j) (V := V) (T := 1) (U := 1) (n' := n') (q := 1) (c := c) (b := 0)
      (Subgroup.one_mem _) hn' hVd (Subgroup.one_mem _)
      (by show (1 : fixedGroup k θ) = 1 * xx hθ j 0; rw [xx_zero, mul_one]) 1
      (fun x => by simp)
      (by
        rintro ⟨-, h2, -⟩
        exact hc h2) (Subgroup.one_mem _)
    refine ⟨kk, V', T', U', j, ?_, hV', hT', hU', b', hb', hC⟩
    simpa using e
  · push Not at hex
    have h0 : ∀ j, V ∈ NegRad (θ := θ) j := by
      intro j
      obtain ⟨c, n', hn', hc⟩ := (e6tCore hθ bad).neg_decomp j hV
      have h := hex j c n' hn' hc
      rw [hc, h]
      change yy hθ j 0 * n' ∈ _
      rw [yy_zero, one_mul]
      exact hn'
    have hl2 := tw_lowers_two hV h0
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact hne hl2
    obtain ⟨j, w, hw⟩ := tw_raise_step hθ hq hFr hcard hm2 hV hA hne
    set u := xx hθ j w with hu
    have hu1 : u ∈ Levi hθ j := xx_mem_levi hθ j _
    have hVr : u * V * u⁻¹ ∈ NegRad (θ := θ) j := (e6tCore hθ bad).conj_negrad j hu1 (h0 j)
    have hV' : u * V * u⁻¹ ∈ Neg (θ := θ) := (e6tCore hθ bad).negrad_le_neg j hVr
    have hinv : u⁻¹ = xx hθ j (-w) := by rw [hu, xx_neg']
    have hw' : ¬ LowersHt m (tM (u * V * u⁻¹) - 1) := by rw [hinv]; exact hw
    obtain ⟨m', hm'1, hm'm, hA', hne'⟩ := exists_exact_level_low (tw_lowers_one hV') m hw'
    have hG := ih m' hm'm (u * V * u⁻¹) hV' hA' hne' hm'1
    refine GoalT.conj hθ (kk := u) ?_
    have : u * (V * 1 * 1) * u⁻¹ = (u * V * u⁻¹) * 1 * 1 := by group
    rw [this]; exact hG

/-- (B) **Base case.**  A non-central cell element has a cell conjugate with one nonzero `U⁺`
simple coordinate. -/
theorem e6t_base_main (hq : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) {V T U : fixedGroup k θ}
    (hV : V ∈ Neg (θ := θ)) (hT : T ∈ Tor hθ) (hU : U ∈ Pos (θ := θ))
    (hg : V * T * U ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ kk : fixedGroup k θ, ∃ V' T' U' : fixedGroup k θ, ∃ j : Fin (Tag.rank .F4),
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg (θ := θ) ∧ T' ∈ Tor hθ ∧
      U' ∈ Pos (θ := θ) ∧ ∃ b : Apar θ j, b ≠ 0 ∧ (e6tCore hθ bad).Coord j U' b := by
  by_cases hex : ∃ j : Fin (Tag.rank .F4), ∃ (c : Apar θ j) (n' : fixedGroup k θ),
      n' ∈ NegRad (θ := θ) j ∧ ∃ (b : Apar θ j) (q : fixedGroup k θ), q ∈ Rad (θ := θ) j ∧
      ∃ ε' : (Apar θ j)ˣ, V = yy hθ j c * n' ∧ U = q * xx hθ j b ∧
        (∀ x, T⁻¹ * xx hθ j x * T⁻¹⁻¹ = xx hθ j ((ε' : Apar θ j) * x)) ∧
        ¬ (b = 0 ∧ c = 0 ∧ (ε' : Apar θ j) = 1)
  · obtain ⟨j, c, n', hn', b, q, hq', ε', hVd, hUd, hε', hnd⟩ := hex
    obtain ⟨kk, V', T', U', e, hV', hT', hU', b', hb', hC⟩ := nondeg_fix (C := e6tCore hθ bad) j
      (apar_card hq hcard j) hT hn' hVd hq' hUd ε' hε' hnd hU
    exact ⟨kk, V', T', U', j, e, hV', hT', hU', b', hb', hC⟩
  · push Not at hex
    have hdeg : ∀ j : Fin (Tag.rank .F4), U ∈ Rad (θ := θ) j ∧ V ∈ NegRad (θ := θ) j ∧
        ∀ x, T⁻¹ * xx hθ j x * T⁻¹⁻¹ = xx hθ j x := by
      intro j
      obtain ⟨q, hq', b, hb⟩ := (e6tCore hθ bad).pos_decomp j hU
      obtain ⟨c, n', hn', hc⟩ := (e6tCore hθ bad).neg_decomp j hV
      obtain ⟨ε', hε'⟩ := ((e6tCore hθ bad).tor_conj j (inv_mem hT)).1
      have h := hex j c n' hn' b q hq' ε' hc hb hε'
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, ?_, fun x => ?_⟩
      · rw [hb, h1]
        change q * xx hθ j 0 ∈ _
        rw [xx_zero, mul_one]; exact hq'
      · rw [hc, h2]
        change yy hθ j 0 * n' ∈ _
        rw [yy_zero, one_mul]; exact hn'
      · have h4 := hε' x
        change T⁻¹ * xx hθ j x * T⁻¹⁻¹ = xx hθ j ((ε' : Apar θ j) * x) at h4
        rw [h4, h3, one_mul]
    have hTc : T ∈ Subgroup.center (fixedGroup k θ) := tor_central hθ hT (fun j x => by
      have h := (hdeg j).2.2 x
      rw [inv_inv] at h
      have e : T * (T⁻¹ * xx hθ j x * T) * T⁻¹ = xx hθ j x := by group
      rw [h] at e
      exact e)
    have hU0 := fun j => (hdeg j).1
    have hV0 := fun j => (hdeg j).2.1
    have hGoal : GoalT hθ (bad := bad) (V * 1 * U) := by
      by_cases hU1 : U = 1
      · by_cases hV1 : V = 1
        · exfalso; apply hg; rw [hU1, hV1]; simpa using hTc
        · obtain ⟨n, hn⟩ := tM_one_ne' hV hV1
          obtain ⟨m, hm1, -, hA, hne'⟩ := exists_exact_level_low (tw_lowers_one hV) n hn
          have := raise_goal hθ (bad := bad) hq hFr hcard m V hV hA hne' hm1
          rw [hU1]
          exact this
      · obtain ⟨n, hn⟩ := tM_one_ne hU hU1
        obtain ⟨m, hm1, -, hA, hne'⟩ := exists_exact_level (tw_raises_one hU) n hn
        exact lower_goal hθ (bad := bad) hq hFr hcard m V U hV hU hA hne' hm1
    obtain ⟨kk, V', T', U', j, e, hV', hT', hU', b, hb, hC⟩ := hGoal
    refine ⟨kk, V', T * T', U', j, ?_, hV', Subgroup.mul_mem _ hT hT', hU', b, hb, hC⟩
    have hc1 : ∀ y : fixedGroup k θ, T * y = y * T := fun y =>
      (Subgroup.mem_center_iff.1 hTc y).symm
    calc kk * (V * T * U) * kk⁻¹ = T * (kk * (V * 1 * U) * kk⁻¹) := by
          have : V * T * U = T * (V * 1 * U) := by rw [← hc1 V]; group
          rw [this]
          have := hc1 kk
          calc kk * (T * (V * 1 * U)) * kk⁻¹ = (kk * T) * (V * 1 * U) * kk⁻¹ := by group
            _ = (T * kk) * (V * 1 * U) * kk⁻¹ := by rw [← this]
            _ = T * (kk * (V * 1 * U) * kk⁻¹) := by group
      _ = V' * (T * T') * U' := by rw [e, ← mul_assoc, ← mul_assoc, hc1 V', mul_assoc V', mul_assoc]

end CFSG.LeanEval.Ore.TwistedE6Core
