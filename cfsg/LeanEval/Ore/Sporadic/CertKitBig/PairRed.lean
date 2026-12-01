module

public import LeanEval.Ore.Sporadic.CertKitBig.Sound

/-!
# CertKitBig: transporter search with an orbit-reduced top level

The set `T = {y ∈ Gp | y g = g2 y}` is stable under left multiplication by elements of `Gp` that
commute with `g2` (for instance powers of `g2`).  So in `no_transporter_red0` only the level-0 images
with level-0 image in the mask `M0` of orbit representatives have to be searched; that every level-0
image is reached from `M0` by generators of such elements is certified by a *forest* (`forestMask`).
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- Forest of orbit-reaching steps; returns the final mask. -/
@[expose] def forestMask (E : Enc n X) (gens : List X) : ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | M, [] => some M
  | M, (v, u, j) :: F =>
    if v < n && j < gens.length && M.testBit u && (E.dg (gens.getD j E.idC) v == u) then
      forestMask E gens (M ||| 2 ^ v) F
    else none

/-- Forest `F` (steps `gens[j] v = u`, `u` already reached) started from the mask `M0` of the
representatives: every bit of the final mask `M'` lies in the `Q`-orbit of a bit of `M0`. -/
theorem forestMask_spec {E : Enc n X} {Q : P n → Prop} (hmul : ∀ a b, Q a → Q b → Q (a * b))
    {gens : List X} (hg : ∀ x ∈ gens, ∃ σ, Q σ ∧ E.PR x σ) {M0 : ℕ} :
    ∀ (F : List (ℕ × ℕ × ℕ)) (M M' : ℕ),
      (∀ w, M.testBit w = true → ∃ h, Q h ∧ M0.testBit (app h w) = true) →
      forestMask E gens M F = some M' →
      ∀ w, M'.testBit w = true → ∃ h, Q h ∧ M0.testBit (app h w) = true := by
  intro F
  induction F with
  | nil =>
    intro M M' hM h
    simp only [forestMask, Option.some.injEq] at h
    subst h; exact hM
  | cons e F ih =>
    obtain ⟨v, u, j⟩ := e
    intro M M' hM h
    simp only [forestMask] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨hv, hj⟩, hu⟩, hd⟩ := hc
      refine ih _ _ ?_ h
      intro w hw
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hw
      rcases hw with hw | hw
      · exact hM w hw
      · have hwv : v = w := hw
        subst hwv
        obtain ⟨σ, hσQ, hσ⟩ := hg (gens.getD j E.idC) (by
          have e : gens.getD j E.idC = gens[j] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [e]; exact List.getElem_mem hj)
        obtain ⟨h0, hh0, hr⟩ := hM u hu
        refine ⟨h0 * σ, hmul _ _ hh0 hσQ, ?_⟩
        rw [app_mul]
        have : app σ v = u := by
          have := E.dg_pr hσ hv
          rw [← this, hd]
        rw [this]; exact hr

/-- Running the forest check on a concatenation is running it successively. -/
theorem forestMask_append (E : Enc n X) (gens : List X) :
    ∀ (F1 F2 : List (ℕ × ℕ × ℕ)) (M M1 : ℕ), forestMask E gens M F1 = some M1 →
      forestMask E gens M (F1 ++ F2) = forestMask E gens M1 F2 := by
  intro F1
  induction F1 with
  | nil =>
    intro F2 M M1 h
    simp only [forestMask, Option.some.injEq] at h
    subst h; rfl
  | cons e F ih =>
    obtain ⟨v, u, j⟩ := e
    intro F2 M M1 h
    simp only [List.cons_append, forestMask] at h ⊢
    split_ifs at h ⊢
    · exact ih F2 _ _ h

/-- **No transporter, top level reduced.** -/
theorem no_transporter_red0 {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X}
    (S : Setup Gp g g2 c) (hm : 1 ≤ m) {gens : List X} {F : List (ℕ × ℕ × ℕ)} {M0 Mf : ℕ}
    (hg : ∀ x ∈ gens, ∃ σ ∈ Gp, c.E.PR x σ ∧ σ * g2 = g2 * σ)
    (hfor : forestMask c.E gens M0 F = some Mf)
    (hall : ∀ t ∈ c.Ts 0 c.E.idC, Mf.testBit (c.E.dg t 0) = true)
    (hsub : ∀ t ∈ c.Ts 0 c.E.idC, c.condK 0 c.E.idC t = true → M0.testBit (c.E.dg t 0) = true →
      c.sub (m - 1) 1 (c.E.mc c.E.idC t) = 0) :
    ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have hmn := S.hmn
  have h0n : 0 < n := by omega
  have hone : (1 : P n) ∈ Gp := Gp.one_mem
  -- cover at level 0 for y
  obtain ⟨τa, hτaG, ta, htaT, hτapr, -, hτai⟩ :=
    S.cover 0 (by omega) 1 hone c.E.idC c.E.idC_pr y hyG hy (fun j hj => absurd hj (by omega))
  have hP0 : Mf.testBit (app y 0) = true := by
    have := hall ta htaT
    rwa [c.E.dg_pr hτapr h0n, hτai, inv_one, one_mul] at this
  obtain ⟨h, ⟨hhG, hhc⟩, hhr⟩ := forestMask_spec (Q := fun σ => σ ∈ Gp ∧ σ * g2 = g2 * σ)
    (fun a b ha hb => ⟨Gp.mul_mem ha.1 hb.1, by
      rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc]⟩)
    (fun x hx => by obtain ⟨σ, h1, h2, h3⟩ := hg x hx; exact ⟨σ, ⟨h1, h3⟩, h2⟩) F (M0 := M0) M0 Mf
    (fun w hw => ⟨1, ⟨hone, by simp⟩, by rw [app_one]; exact hw⟩) hfor _ hP0
  set y1 := h * y with hy1
  have hy1G : y1 ∈ Gp := Gp.mul_mem hhG hyG
  have hy1g : y1 * g = g2 * y1 := by
    rw [hy1, mul_assoc, hy, ← mul_assoc, hhc, mul_assoc]
  have hy10 : M0.testBit (app y1 0) = true := by rw [hy1, app_mul]; exact hhr
  obtain ⟨τb, hτbG, tb, htbT, hτbpr, -, hτbi⟩ :=
    S.cover 0 (by omega) 1 hone c.E.idC c.E.idC_pr y1 hy1G hy1g (fun j hj => absurd hj (by omega))
  have hdb : c.E.dg tb 0 = app y1 0 := by
    rw [c.E.dg_pr hτbpr h0n, hτbi, inv_one, one_mul]
  have hgood := good_of_comm S hy1G hy1g
  have hcond : c.condK 0 c.E.idC tb = true := by
    refine condK_of_good S (by omega) (hgood.1 0 (by omega)).1 (hgood.1 0 (by omega)).2 ?_
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [c.E.dg_pr c.E.idC_pr (by rw [hdb]; exact app_lt _ h0n), app_one, hdb]
  have h0sub := hsub tb htbT hcond (by rw [hdb]; exact hy10)
  have h1 := sub_sound S (m - 1) 1 (by omega) τb (c.E.mc c.E.idC tb)
    (by simpa using c.E.mc_pr c.E.idC_pr hτbpr) hτbG
  rw [h0sub] at h1
  have hY : y1 ∈ Yc c.E m c.FXs c.lab Gp g g2 1 (c.E.mc c.E.idC tb) := by
    rw [mem_Yc]
    refine ⟨hy1G, hy1g, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [c.E.dg_pr (c.E.mc_pr c.E.idC_pr hτbpr) h0n, one_mul, ← c.E.dg_pr hτbpr h0n]
    rw [hdb]
  have h2 := Finset.card_pos.2 ⟨y1, hY⟩
  omega

end CFSG.LeanEval.Ore.CertKitBig
