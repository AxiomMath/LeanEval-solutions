module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue

/-!
# Fi22: orbit representatives for the dead-subtree search

`Cset_bound_reps`: it suffices to refute one representative `r` per orbit of `Cset c Gp g i` acting on
the candidates `v`.  `gensOK`/`forestOK`/`repsOK` are Boolean checkers for the hypothesis.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

/-- An element of `Cset c Gp g i` has an alive image of the next base point. -/
theorem alive_of_Cset {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c) {i : ℕ} (hi : i < 6)
    {y : P} (hy : y ∈ Cset c Gp g i) :
    app y (c.bpt i) ∈ c.cands i [] ∧ c.okV i [] [] (app y (c.bpt i)) = true ∧
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i (app y (c.bpt i)))]
        [c.TRI (c.off i + c.pos i (app y (c.bpt i)))] ≠ 0 := by
  rw [mem_Cset] at hy
  obtain ⟨hyG, hyc, hyfix⟩ := hy
  have hx1 : PL [] (1 : P) := PL_nil
  have hxi1 : PL [] (1 : P)⁻¹ := by rw [inv_one]; exact PL_nil
  obtain ⟨k, hk, τ, hτG, hτ1, hτ2, hpos, hcands, hok, hY⟩ :=
    step_fact S hyG Gp.one_mem hx1 hxi1 hyc hi
      (fun j hj => by rw [app_one, hyfix j hj])
  refine ⟨hcands, hok, ?_⟩
  have hpos' : c.pos i (app y (c.bpt i)) = k := hpos
  rw [hpos']
  have hxτ : PL ([] ++ [c.TR (c.off i + k)]) ((1 : P) * τ) := PL_snoc hx1 hτ1
  have hxτi : PL (c.TRI (c.off i + k) :: []) ((1 : P) * τ)⁻¹ := by
    rw [mul_inv_rev]; exact PL_cons hxi1 hτ2
  have h1 := sub_sound S (5 - i) (i + 1) (by omega) _ _ _ (Gp.mul_mem Gp.one_mem hτG) hxτ hxτi
  simp only [List.nil_append] at h1 hY
  intro h
  rw [h] at h1
  have h2 := Finset.card_pos.2 ⟨y, hY⟩
  omega

theorem Cset_mul {Gp : Subgroup P} {g : P} {c : Cfg} {i : ℕ} {h y : P} (hh : h ∈ Cset c Gp g i)
    (hy : y ∈ Cset c Gp g i) : h * y ∈ Cset c Gp g i := by
  have hy' := mem_Cset.1 hy
  have hh' := mem_Cset.1 hh
  rw [mem_Cset]
  refine ⟨Gp.mul_mem hh'.1 hy'.1, ?_, ?_⟩
  · rw [mul_assoc, hy'.2.1, ← mul_assoc, hh'.2.1, mul_assoc]
  · intro j hj
    rw [app_mul, hy'.2.2 j hj, hh'.2.2 j hj]

theorem Cset_step_reps {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A R : ℕ → List ℕ)
    (hA : ∀ i < 6, ∀ v ∈ c.cands i [], v ∈ A i ∨ ∃ r ∈ R i, ∃ h ∈ Cset c Gp g i, app h v = r)
    (hR : ∀ i < 6, ∀ r ∈ R i, r ∉ A i ∧ (c.okV i [] [] r = false ∨
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)] [c.TRI (c.off i + c.pos i r)] = 0))
    {i : ℕ} (hi : i < 6) :
    (Cset c Gp g i).card ≤ (A i).length * (Cset c Gp g (i + 1)).card := by
  classical
  have himg : (Cset c Gp g i).image (fun y => app y (c.bpt i)) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [List.mem_toFinset]
    obtain ⟨hcands, -, -⟩ := alive_of_Cset S hi hy
    rcases hA i hi _ hcands with h | ⟨r, hr, h, hh, hhr⟩
    · exact h
    · exfalso
      have hmem : h * y ∈ Cset c Gp g i := Cset_mul hh hy
      obtain ⟨-, hok, hsub⟩ := alive_of_Cset S hi hmem
      rw [app_mul, hhr] at hok hsub
      obtain ⟨-, hdead⟩ := hR i hi r hr
      rcases hdead with h1 | h1
      · rw [hok] at h1; exact absurd h1 (by simp)
      · exact hsub h1
  have hfib : ∀ a ∈ (Cset c Gp g i).image (fun y => app y (c.bpt i)),
      ((Cset c Gp g i).filter fun y => app y (c.bpt i) = a).card ≤ (Cset c Gp g (i + 1)).card := by
    intro a ha
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 ha
    rw [mem_Cset] at hy0
    obtain ⟨hy0G, hy0c, hy0fix⟩ := hy0
    refine Finset.card_le_card_of_injOn (fun y => y0⁻¹ * y) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      obtain ⟨hy, hya⟩ := hy
      rw [mem_Cset] at hy
      obtain ⟨hyG, hyc, hyfix⟩ := hy
      simp only [Finset.mem_coe]
      rw [mem_Cset]
      refine ⟨Gp.mul_mem (Gp.inv_mem hy0G) hyG, ?_, ?_⟩
      · calc y0⁻¹ * y * g = y0⁻¹ * (y * g) := by rw [mul_assoc]
          _ = y0⁻¹ * (g * y) := by rw [hyc]
          _ = (y0⁻¹ * g) * y := by rw [mul_assoc]
          _ = (g * y0⁻¹) * y := by
              congr 1
              calc y0⁻¹ * g = y0⁻¹ * g * y0 * y0⁻¹ := by group
                _ = y0⁻¹ * (g * y0) * y0⁻¹ := by group
                _ = y0⁻¹ * (y0 * g) * y0⁻¹ := by rw [← hy0c]
                _ = g * y0⁻¹ := by group
          _ = g * (y0⁻¹ * y) := by rw [mul_assoc]
      · intro j hj
        rw [app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hyfix j hlt]
          have := app_inv_app y0 (c.bpt j)
          rwa [hy0fix j hlt] at this
        · obtain rfl : j = i := by omega
          rw [hya]
          exact app_inv_app y0 (c.bpt j)
    · intro y1 hy1 y2 hy2 h
      simpa using h
  calc (Cset c Gp g i).card ≤ (Cset c Gp g (i + 1)).card *
        ((Cset c Gp g i).image (fun y => app y (c.bpt i))).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset c Gp g (i + 1)).card * (A i).length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ (A i).toFinset.card := Finset.card_le_card himg
          _ ≤ (A i).length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

theorem Cset_bound_reps {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A R : ℕ → List ℕ)
    (hA : ∀ i < 6, ∀ v ∈ c.cands i [], v ∈ A i ∨ ∃ r ∈ R i, ∃ h ∈ Cset c Gp g i, app h v = r)
    (hR : ∀ i < 6, ∀ r ∈ R i, r ∉ A i ∧ (c.okV i [] [] r = false ∨
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)] [c.TRI (c.off i + c.pos i r)] = 0)) :
    (Cset c Gp g 0).card ≤ (A 0).length * ((A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * (A 5).length)))) := by
  have h0 := Cset_step_reps S A R hA hR (i := 0) (by omega)
  have h1 := Cset_step_reps S A R hA hR (i := 1) (by omega)
  have h2 := Cset_step_reps S A R hA hR (i := 2) (by omega)
  have h3 := Cset_step_reps S A R hA hR (i := 3) (by omega)
  have h4 := Cset_step_reps S A R hA hR (i := 4) (by omega)
  have h5 := Cset_step_reps S A R hA hR (i := 5) (by omega)
  have h6 := Cset_six S
  have k5 : (Cset c Gp g 5).card ≤ (A 5).length := by
    have := Nat.mul_le_mul_left (A 5).length h6
    have h5' : (Cset c Gp g 5).card ≤ (A 5).length * (Cset c Gp g 6).card := h5
    omega
  have k4 : (Cset c Gp g 4).card ≤ (A 4).length * (A 5).length :=
    h4.trans (Nat.mul_le_mul_left _ k5)
  have k3 : (Cset c Gp g 3).card ≤ (A 3).length * ((A 4).length * (A 5).length) :=
    h3.trans (Nat.mul_le_mul_left _ k4)
  have k2 : (Cset c Gp g 2).card ≤
      (A 2).length * ((A 3).length * ((A 4).length * (A 5).length)) :=
    h2.trans (Nat.mul_le_mul_left _ k3)
  have k1 : (Cset c Gp g 1).card ≤ (A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * (A 5).length))) :=
    h1.trans (Nat.mul_le_mul_left _ k2)
  exact h0.trans (Nat.mul_le_mul_left _ k1)

/-! ### Boolean checkers -/

/-- Bitmask of a list of points. -/
@[expose] def maskOf : List ℕ → ℕ
  | [] => 0
  | r :: l => 2 ^ r ||| maskOf l

theorem testBit_maskOf (l : List ℕ) (w : ℕ) : (maskOf l).testBit w = true ↔ w ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons r l ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- The generators of level `i`: elements of `Gp` commuting with `g` and fixing `b_0 .. b_{i-1}`. -/
@[expose] noncomputable def gensOK (c : Cfg) (mem : ℕ → Bool) (i : ℕ) (gens : List ℕ) : Bool :=
  gens.all fun x => mem x && (mc x c.cg == mc c.cg x) &&
    (List.range i).all fun m => dg x (c.bpt m) == c.bpt m

theorem PR_unique {x : ℕ} {σ τ : P} (hσ : PR x σ) (hτ : PR x τ) : σ = τ := by
  ext ⟨k, hk⟩
  have h1 := dg_pr hσ hk
  have h2 := dg_pr hτ hk
  simp only [app, hk, dite_true] at h1 h2
  exact h1.symm.trans h2

theorem gensOK_spec {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c) {mem : ℕ → Bool}
    (hmem : ∀ x, mem x = true → ∃ σ ∈ Gp, PR x σ) {i : ℕ} (hi : i ≤ 6) {gens : List ℕ}
    (h : gensOK c mem i gens = true) : ∀ x ∈ gens, ∃ σ ∈ Cset c Gp g i, PR x σ := by
  intro x hx
  unfold gensOK at h
  rw [List.all_eq_true] at h
  have hx' := h x hx
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hx'
  obtain ⟨⟨hm, hc⟩, hfix⟩ := hx'
  obtain ⟨σ, hσG, hσ⟩ := hmem x hm
  refine ⟨σ, ?_, hσ⟩
  rw [mem_Cset]
  refine ⟨hσG, ?_, fun j hj => ?_⟩
  · have h1 : PR (mc x c.cg) (σ * g) := mc_pr hσ S.cg_pr
    have h2 : PR (mc c.cg x) (g * σ) := mc_pr S.cg_pr hσ
    rw [hc] at h1
    exact PR_unique h1 h2
  · have := hfix j hj
    rwa [dg_pr hσ (S.bp_lt j (by omega))] at this

/-- Forest of orbit-reaching steps; returns the final mask. -/
@[expose] noncomputable def forestMask (gens : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | M, [] => some M
  | M, (v, u, j) :: F =>
    if v < 3510 && j < gens.length && M.testBit u && (dg (gens.getD j 0) v == u) then
      forestMask gens (M ||| 2 ^ v) F
    else none

/-- The forest of level `i` reaches every candidate that is not in `A_i` from the representatives. -/
@[expose] noncomputable def forestOK (c : Cfg) (A : List (List ℕ)) (i : ℕ) (R : List ℕ)
    (gens : List ℕ) (F : List (ℕ × ℕ × ℕ)) : Bool :=
  match forestMask gens (maskOf R) F with
  | none => false
  | some M => (c.cands i []).all fun v => (maskOf (A.getD i [])).testBit v || M.testBit v

/-- Representatives are outside `A_i` and are dead. -/
@[expose] noncomputable def repsOK (c : Cfg) (A : List (List ℕ)) (i : ℕ) (R : List ℕ) : Bool :=
  R.all fun r => !(A.getD i []).contains r &&
    (!(c.okV i [] [] r) || c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)]
      [c.TRI (c.off i + c.pos i r)] == 0)

theorem forestMask_spec {Gp : Subgroup P} {g : P} {c : Cfg} {i : ℕ} (hi : i ≤ 6) {gens : List ℕ}
    (hg : ∀ x ∈ gens, ∃ σ ∈ Cset c Gp g i, PR x σ) {R : List ℕ} :
    ∀ (F : List (ℕ × ℕ × ℕ)) (M M' : ℕ),
      (∀ w, M.testBit w = true → ∃ h ∈ Cset c Gp g i, app h w ∈ R) →
      forestMask gens M F = some M' →
      ∀ w, M'.testBit w = true → ∃ h ∈ Cset c Gp g i, app h w ∈ R := by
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
      have hc' : (v < 3510 ∧ j < gens.length) ∧ M.testBit u = true := ⟨⟨hv, hj⟩, hu⟩
      refine ih _ _ ?_ h
      intro w hw
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hw
      rcases hw with hw | hw
      · exact hM w hw
      · have hwv : v = w := hw
        subst hwv
        obtain ⟨⟨hv, hj⟩, hu⟩ := hc'
        obtain ⟨σ, hσC, hσ⟩ := hg (gens.getD j 0) (by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
        obtain ⟨h0, hh0, hr⟩ := hM u hu
        refine ⟨h0 * σ, Cset_mul hh0 hσC, ?_⟩
        rw [app_mul]
        have : app σ v = u := by
          have := dg_pr hσ hv
          rw [← this, hd]
        rw [this]; exact hr

theorem forestOK_spec {Gp : Subgroup P} {g : P} {c : Cfg} {A : List (List ℕ)} {i : ℕ} (hi : i ≤ 6)
    {R : List ℕ} {gens : List ℕ} {F : List (ℕ × ℕ × ℕ)}
    (hg : ∀ x ∈ gens, ∃ σ ∈ Cset c Gp g i, PR x σ) (h : forestOK c A i R gens F = true) :
    ∀ v ∈ c.cands i [], v ∈ A.getD i [] ∨ ∃ r ∈ R, ∃ h ∈ Cset c Gp g i, app h v = r := by
  unfold forestOK at h
  split at h
  · exact absurd h (by simp)
  · rename_i M hM
    rw [List.all_eq_true] at h
    intro v hv
    have := h v hv
    rw [Bool.or_eq_true, testBit_maskOf] at this
    rcases this with h1 | h1
    · exact Or.inl h1
    · right
      have hinit : ∀ w, (maskOf R).testBit w = true → ∃ h ∈ Cset c Gp g i, app h w ∈ R := by
        intro w hw
        refine ⟨1, ?_, by rw [app_one]; exact (testBit_maskOf R w).1 hw⟩
        rw [mem_Cset]
        exact ⟨Gp.one_mem, by simp, fun j _ => by rw [app_one]⟩
      obtain ⟨h0, hh0, hr⟩ := forestMask_spec hi hg F _ M hinit hM v h1
      exact ⟨_, hr, h0, hh0, rfl⟩

theorem repsOK_spec {c : Cfg} {A : List (List ℕ)} {i : ℕ} {R : List ℕ}
    (h : repsOK c A i R = true) : ∀ r ∈ R, r ∉ A.getD i [] ∧ (c.okV i [] [] r = false ∨
      c.sub (5 - i) (i + 1) [c.TR (c.off i + c.pos i r)] [c.TRI (c.off i + c.pos i r)] = 0) := by
  unfold repsOK at h
  rw [List.all_eq_true] at h
  intro r hr
  have := h r hr
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 this
  refine ⟨fun hm => ?_, ?_⟩
  · have := List.contains_iff_mem.2 hm
    rw [this] at h1; simp at h1
  · simpa using h2

/-- **Checked orbit-representative bound.** -/
theorem Cset_bound_checked {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    {mem : ℕ → Bool} (hmem : ∀ x, mem x = true → ∃ σ ∈ Gp, PR x σ)
    (A : List (List ℕ)) (R gens : List (List ℕ)) (F : List (List (ℕ × ℕ × ℕ)))
    (hgens : ∀ i < 6, gensOK c mem i (gens.getD i []) = true)
    (hforest : ∀ i < 6, forestOK c A i (R.getD i []) (gens.getD i []) (F.getD i []) = true)
    (hreps : ∀ i < 6, repsOK c A i (R.getD i []) = true) :
    (Cset c Gp g 0).card ≤ (A.getD 0 []).length * ((A.getD 1 []).length * ((A.getD 2 []).length *
      ((A.getD 3 []).length * ((A.getD 4 []).length * (A.getD 5 []).length)))) :=
  Cset_bound_reps S (fun i => A.getD i []) (fun i => R.getD i [])
    (fun i hi => forestOK_spec (by omega) (gensOK_spec S hmem (by omega) (hgens i hi))
      (hforest i hi))
    (fun i hi => repsOK_spec (hreps i hi))

end CFSG.LeanEval.Ore.Fi22S
