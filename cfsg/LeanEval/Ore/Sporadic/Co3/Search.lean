module

public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Co3: kernel search for centraliser / transporter bounds

Permutations of `Fin 276` are coded as packed natural numbers (9 bits per point, the corpus's
`pg`/`pcomp`/`pidn`); `PR x σ` says that `x` codes `σ`.  `Cfg.sub` is a depth-first search
through the stabiliser chain (base points `0..6`); its soundness (`sub_sound`) bounds the number of
elements `y ∈ Gp` with `y g = g2 y` that agree with a given partial product `x`.  Pruning uses the
orbit labels of the pointwise stabilisers of the first `j` base points (`tlab` on points, `plab` on
ordered pairs), transported by the inverse `xi` of the partial product.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

abbrev P := Perm (Fin 276)

/-- Image of a point (junk `k` if out of range). -/
@[expose] def app (x : P) (k : ℕ) : ℕ := if h : k < 276 then (x ⟨k, h⟩).val else k

theorem app_lt (x : P) {k : ℕ} (hk : k < 276) : app x k < 276 := by
  simp [app, hk]

theorem app_mul (x y : P) (k : ℕ) : app (x * y) k = app x (app y k) := by
  by_cases hk : k < 276
  · have h2 : app y k < 276 := app_lt y hk
    simp [app, hk, h2]
  · simp [app, hk]

theorem app_one (k : ℕ) : app (1 : P) k = k := by
  by_cases hk : k < 276 <;> simp [app, hk]

theorem app_inv_app (x : P) (k : ℕ) : app x⁻¹ (app x k) = k := by
  rw [← app_mul, inv_mul_cancel, app_one]

theorem app_app_inv (x : P) (k : ℕ) : app x (app x⁻¹ k) = k := by
  rw [← app_mul, mul_inv_cancel, app_one]

theorem eq_of_app {x y : P} (h : ∀ k < 276, app x k = app y k) : x = y := by
  refine Equiv.ext fun i => Fin.ext ?_
  have := h i.1 i.2
  simpa [app, i.2] using this

/-- `x` is the packed code of `σ`. -/
@[expose] def PR (x : ℕ) (σ : P) : Prop := PRep 276 9 x σ

@[expose] noncomputable def dg (c k : ℕ) : ℕ := pg 9 (mask 9) c k

@[expose] noncomputable def mc (s t : ℕ) : ℕ := pcomp 276 9 (mask 9) s t

@[expose] noncomputable def idC : ℕ := pidn 276 9

theorem dg_pr {x : ℕ} {σ : P} (h : PR x σ) {k : ℕ} (hk : k < 276) : dg x k = app σ k := by
  have := h ⟨k, hk⟩
  simpa [dg, app, hk] using this

theorem mc_pr {x y : ℕ} {σ τ : P} (hx : PR x σ) (hy : PR y τ) : PR (mc x y) (σ * τ) :=
  prep_pcomp (by norm_num) hx hy

theorem idC_pr : PR idC 1 := prep_pidn (by norm_num) (by norm_num)

theorem pr_unique {x : ℕ} {σ τ : P} (h1 : PR x σ) (h2 : PR x τ) : σ = τ :=
  Equiv.ext fun i => Fin.ext ((h1 i).symm.trans (h2 i))

/-! ### The search -/

/-- Point label of `p` for level `j` (9 bits per point). -/
@[expose] def tlab (LT : ℕ → ℕ) (j p : ℕ) : ℕ := Nat.shiftRight (LT j) (9 * p) % 512

/-- Pair label of `(p, q)` for level `j` (7 bits per ordered pair). -/
@[expose] def plab (LP : ℕ → ℕ) (j p q : ℕ) : ℕ := Nat.shiftRight (LP j) (7 * (276 * p + q)) % 128

structure Cfg where
  LT : ℕ → ℕ
  LP : ℕ → ℕ
  Ts : ℕ → List (ℕ × ℕ)
  GPP : List (ℕ × ℕ)
  FX : List (List ℕ × List ℕ)
  cg : ℕ
  cg2 : ℕ

/-- Label profile (as a power sum) of the image under `xi` of a list of points. -/
@[expose] noncomputable def hsumT (LT : ℕ → ℕ) (j xi : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun y => 2 ^ (9 * tlab LT j (dg xi y))).sum

/-- Label profile of a list of points. -/
@[expose] def hsumR (LT : ℕ → ℕ) (j : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun y => 2 ^ (9 * tlab LT j y)).sum

/-- Necessary condition on the images of the first `i + 1` base points.  `x` is a partial product,
`xi` its inverse. -/
@[expose] noncomputable def Cfg.condK (c : Cfg) (i x xi : ℕ) : Bool :=
  (c.FX.all fun fp => hsumT c.LT (i + 1) xi fp.2 == hsumR c.LT (i + 1) fp.1) &&
  c.GPP.all fun pr => (List.range (i + 1)).all fun jj =>
    tlab c.LT (i + 1) (dg xi (dg pr.2 (dg x jj))) == tlab c.LT (i + 1) (dg pr.1 jj) &&
    (decide (3 < i + 1) || c.GPP.all fun pr2 => (List.range (i + 1)).all fun kk =>
      plab c.LP (i + 1) (dg xi (dg pr.2 (dg x jj))) (dg xi (dg pr2.2 (dg x kk))) ==
        plab c.LP (i + 1) (dg pr.1 jj) (dg pr2.1 kk))

@[expose] noncomputable def Cfg.leafK (c : Cfg) (x : ℕ) : Bool :=
  (List.range 276).all fun k => dg (mc x c.cg) k == dg (mc c.cg2 x) k

@[expose] noncomputable def Cfg.sub (c : Cfg) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, x, _ => if c.leafK x then 1 else 0
  | r + 1, i, x, xi => ((c.Ts i).map fun p =>
      if c.condK i (mc x p.1) (mc p.2 xi) then c.sub r (i + 1) (mc x p.1) (mc p.2 xi) else 0).sum

/-! ### Semantics -/

structure Setup (Gp : Subgroup P) (g g2 : P) (c : Cfg) : Prop where
  GPP_spec : ∀ pr ∈ c.GPP, ∃ e : ℕ, PR pr.1 (g ^ e) ∧ PR pr.2 (g2 ^ e)
  FX_spec : ∀ fp ∈ c.FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 276) ∧
    (∀ y ∈ fp.2, y < 276) ∧ (∀ y < 276, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
    (∀ y < 276, (y ∈ fp.2 ↔ app (g2 ^ e) y = y))
  cg_pr : PR c.cg g
  cg2_pr : PR c.cg2 g2
  tlab_inv : ∀ j, 1 ≤ j → j ≤ 7 → ∀ σ ∈ Gp, (∀ m < j, app σ m = m) → ∀ p < 276,
    tlab c.LT j (app σ p) = tlab c.LT j p
  plab_inv : ∀ j, 1 ≤ j → j ≤ 3 → ∀ σ ∈ Gp, (∀ m < j, app σ m = m) → ∀ p q, p < 276 → q < 276 →
    plab c.LP j (app σ p) (app σ q) = plab c.LP j p q
  Ts_mem : ∀ i < 7, ∀ pr ∈ c.Ts i, ∃ τ ∈ Gp, PR pr.1 τ ∧ PR pr.2 τ⁻¹
  cover : ∀ i < 7, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ τ ∈ Gp, ∃ pr ∈ c.Ts i, PR pr.1 τ ∧ PR pr.2 τ⁻¹ ∧ (∀ j < i, app τ j = j) ∧
      app τ i = app x i
  base : ∀ x ∈ Gp, (∀ j < 7, app x j = j) → x = 1

theorem condK_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {y X : P} {x xi : ℕ} (hy : y ∈ Gp) (hX : X ∈ Gp) (hx : PR x X) (hxi : PR xi X⁻¹)
    (hyc : y * g = g2 * y) {i : ℕ} (hi : i < 7)
    (hxy : ∀ j ≤ i, app X j = app y j) : c.condK i x xi = true := by
  have hpow : ∀ e : ℕ, y * g ^ e = g2 ^ e * y := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]
  set s : P := X⁻¹ * y with hs
  have hsG : s ∈ Gp := Gp.mul_mem (Gp.inv_mem hX) hy
  have hsfix : ∀ m < i + 1, app s m = m := by
    intro m hm
    rw [hs, app_mul, ← hxy m (by omega), app_inv_app]
  have hV : ∀ (b : ℕ) (e : ℕ), PR b (g2 ^ e) → ∀ jj ≤ i,
      dg xi (dg b (dg x jj)) = app s (app (g ^ e) jj) := by
    intro b e hb jj hjj
    have hjj' : jj < 276 := by omega
    rw [dg_pr hx hjj', dg_pr hb (app_lt _ hjj'), dg_pr hxi (app_lt _ (app_lt _ hjj')), hxy jj hjj,
      hs, app_mul]
    have h1 := congrArg (fun z => app z jj) (hpow e)
    simp only [app_mul] at h1
    exact congrArg (app X⁻¹) h1.symm
  have hprof : ∀ fp ∈ c.FX, hsumT c.LT (i + 1) xi fp.2 = hsumR c.LT (i + 1) fp.1 := by
    intro fp hfp
    obtain ⟨e, hn1, hn2, hl1, hl2, hi1, hi2⟩ := S.FX_spec fp hfp
    have hpe := hpow e
    have hpe' : g ^ e * y⁻¹ = y⁻¹ * g2 ^ e := by
      calc g ^ e * y⁻¹ = y⁻¹ * (y * g ^ e) * y⁻¹ := by group
        _ = y⁻¹ * (g2 ^ e * y) * y⁻¹ := by rw [hpe]
        _ = y⁻¹ * g2 ^ e := by group
    unfold hsumT hsumR
    rw [← List.sum_toFinset (fun a => 2 ^ (9 * tlab c.LT (i + 1) (dg xi a))) hn2,
      ← List.sum_toFinset (fun a => 2 ^ (9 * tlab c.LT (i + 1) a)) hn1]
    refine Finset.sum_nbij' (fun a => app y⁻¹ a) (fun z => app y z) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [List.mem_toFinset] at ha ⊢
      have ha' := hl2 a ha
      rw [hi1 _ (app_lt _ ha')]
      have h2 := (hi2 a ha').1 ha
      have := congrArg (fun z => app z a) hpe'
      simp only [app_mul] at this
      rw [this, h2]
    · intro z hz
      rw [List.mem_toFinset] at hz ⊢
      have hz' := hl1 z hz
      rw [hi2 _ (app_lt _ hz')]
      have h2 := (hi1 z hz').1 hz
      have := congrArg (fun w => app w z) hpe
      simp only [app_mul] at this
      rw [← this, h2]
    · intro a ha
      rw [List.mem_toFinset] at ha
      exact app_app_inv y a
    · intro z hz
      rw [List.mem_toFinset] at hz
      exact app_inv_app y z
    · intro a ha
      rw [List.mem_toFinset] at ha
      have ha' := hl2 a ha
      have hw : app y⁻¹ a < 276 := app_lt _ ha'
      have e1 : dg xi a = app s (app y⁻¹ a) := by
        rw [dg_pr hxi ha', hs, app_mul, app_app_inv]
      rw [e1, S.tlab_inv (i + 1) (by omega) (by omega) s hsG hsfix _ hw]
  unfold Cfg.condK
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨hprof, ?_⟩
  intro pr hpr jj hjj
  obtain ⟨e, h1, h2⟩ := S.GPP_spec pr hpr
  have hjj' : jj < 276 := by omega
  rw [hV pr.2 e h2 jj (by omega), dg_pr h1 hjj']
  refine ⟨S.tlab_inv (i + 1) (by omega) (by omega) s hsG hsfix _ (app_lt _ hjj'), ?_⟩
  by_cases h3 : 3 < i + 1
  · exact Or.inl h3
  · refine Or.inr ?_
    intro pr2 hpr2 kk hkk
    obtain ⟨e2, h1', h2'⟩ := S.GPP_spec pr2 hpr2
    have hkk' : kk < 276 := by omega
    rw [hV pr2.2 e2 h2' kk (by omega), dg_pr h1' hkk']
    exact S.plab_inv (i + 1) (by omega) (by omega) s hsG hsfix _ _ (app_lt _ hjj')
      (app_lt _ hkk')

open Classical in
/-- Commuting group elements below a node. -/
noncomputable def Yc (Gp : Subgroup P) (g g2 : P) (i c' : ℕ) : Finset P :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, dg c' j = app y j

theorem mem_Yc {Gp : Subgroup P} {g g2 : P} {i c' : ℕ} {y : P} :
    y ∈ Yc Gp g g2 i c' ↔ y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, dg c' j = app y j := by
  unfold Yc
  simp

attribute [irreducible] Yc

theorem list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

theorem card_le_sum_of_cover {α β : Type*} [DecidableEq β] (L : List α) (F : α → Finset β) :
    ∀ S : Finset β, (∀ y ∈ S, ∃ t ∈ L, y ∈ F t) → S.card ≤ (L.map fun t => (F t).card).sum := by
  induction L with
  | nil =>
    intro S hS
    have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨t, ht, _⟩ := hS y hy
      simp at ht
    simp [this]
  | cons a L ih =>
    intro S hS
    have h1 : S ⊆ F a ∪ S.filter (fun y => y ∉ F a) := by
      intro y hy
      by_cases h : y ∈ F a
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, h⟩)
    have h2 := ih (S.filter (fun y => y ∉ F a)) (by
      intro y hy
      obtain ⟨hyS, hyn⟩ := Finset.mem_filter.1 hy
      obtain ⟨t, ht, hyt⟩ := hS y hyS
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hyt hyn
      · exact ⟨t, ht, hyt⟩)
    calc S.card ≤ (F a ∪ S.filter (fun y => y ∉ F a)).card := Finset.card_le_card h1
      _ ≤ (F a).card + (S.filter (fun y => y ∉ F a)).card := Finset.card_union_le _ _
      _ ≤ _ := by rw [List.map_cons, List.sum_cons]; omega

theorem leafK_of_comm {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    {x : ℕ} {X : P} (hx : PR x X) (h : X * g = g2 * X) : c.leafK x = true := by
  unfold Cfg.leafK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro k hk
  rw [dg_pr (mc_pr hx S.cg_pr) hk, dg_pr (mc_pr S.cg2_pr hx) hk, h]

theorem sub_sound {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c) :
    ∀ r i : ℕ, r + i = 7 → ∀ (x xi : ℕ) (X : P), X ∈ Gp → PR x X → PR xi X⁻¹ →
      (Yc Gp g g2 i x).card ≤ c.sub r i x xi := by
  intro r
  induction r with
  | zero =>
    intro i hi x xi X hX hx hxi
    obtain rfl : i = 7 := by omega
    have hsub : ∀ y ∈ Yc Gp g g2 7 x, y = X := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have h1 : X⁻¹ * y = 1 := by
        apply S.base _ (Gp.mul_mem (Gp.inv_mem hX) hyG)
        intro j hj
        rw [app_mul, ← hpre j hj, dg_pr hx (by omega), app_inv_app]
      exact (inv_mul_eq_one.1 h1).symm
    by_cases hl : c.leafK x = true
    · have h1 : c.sub 0 7 x xi = 1 := by simp [Cfg.sub, hl]
      rw [h1]
      calc (Yc Gp g g2 7 x).card ≤ ({X} : Finset P).card :=
            Finset.card_le_card (fun y hy => Finset.mem_singleton.2 (hsub y hy))
        _ = 1 := Finset.card_singleton X
    · have h1 : c.sub 0 7 x xi = 0 := by simp [Cfg.sub, hl]
      have hempty : Yc Gp g g2 7 x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyx := hsub y hy
        subst hyx
        rw [mem_Yc] at hy
        exact hl (leafK_of_comm S hx hy.2.1)
      rw [hempty, h1]; simp
  | succ r ih =>
    intro i hi x xi X hX hx hxi
    have hi7 : i < 7 := by omega
    let F : ℕ × ℕ → Finset P := fun p =>
      if c.condK i (mc x p.1) (mc p.2 xi) = true
      then Yc Gp g g2 (i + 1) (mc x p.1) else ∅
    have hcov : ∀ y ∈ Yc Gp g g2 i x, ∃ p ∈ c.Ts i, y ∈ F p := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have hfix : ∀ j < i, app (X⁻¹ * y) j = j := by
        intro j hj
        rw [app_mul, ← hpre j hj, dg_pr hx (by omega), app_inv_app]
      obtain ⟨τ, hτG, p, hpT, hp1, hp2, hτfix, hτi⟩ := S.cover i hi7 (X⁻¹ * y)
        (Gp.mul_mem (Gp.inv_mem hX) hyG) hfix
      refine ⟨p, hpT, ?_⟩
      have hdig : ∀ j ≤ i, app (X * τ) j = app y j := by
        intro j hj
        rw [app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hτfix j hlt, ← hpre j hlt, dg_pr hx (by omega)]
        · obtain rfl : j = i := by omega
          rw [hτi, ← app_mul, mul_inv_cancel_left]
      have hxτ : PR (mc x p.1) (X * τ) := mc_pr hx hp1
      have hxτi : PR (mc p.2 xi) (X * τ)⁻¹ := by
        rw [mul_inv_rev]; exact mc_pr hp2 hxi
      have hcond := condK_of_comm S hyG (Gp.mul_mem hX hτG) hxτ hxτi hgood hi7 hdig
      simp only [F, hcond, if_true]
      rw [mem_Yc]
      refine ⟨hyG, hgood, fun j hj => ?_⟩
      rw [dg_pr hxτ (by omega)]
      exact hdig j (by omega)
    refine le_trans (card_le_sum_of_cover (c.Ts i) F _ hcov) ?_
    unfold Cfg.sub
    refine list_sum_le_sum _ _ _ fun p hp => ?_
    obtain ⟨τ, hτ, hτ1, hτ2⟩ := S.Ts_mem i hi7 p hp
    have hxτ : PR (mc x p.1) (X * τ) := mc_pr hx hτ1
    have hxτi : PR (mc p.2 xi) (X * τ)⁻¹ := by
      rw [mul_inv_rev]; exact mc_pr hτ2 hxi
    by_cases hc : c.condK i (mc x p.1) (mc p.2 xi) = true
    · simp only [F, hc, if_true]
      exact ih (i + 1) (by omega) _ _ (X * τ) (Gp.mul_mem hX hτ) hxτ hxτi
    · simp [F, hc]

theorem no_transporter {Gp : Subgroup P} {g g2 : P} {c : Cfg} (S : Setup Gp g g2 c)
    (h : c.sub 7 0 idC idC = 0) : ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have h1 := sub_sound S 7 0 rfl idC idC 1 Gp.one_mem idC_pr (by rw [inv_one]; exact idC_pr)
  rw [h] at h1
  have : y ∈ Yc Gp g g2 0 idC := by
    rw [mem_Yc]
    exact ⟨hyG, hy, fun j hj => absurd hj (by omega)⟩
  have h2 := Finset.card_pos.2 ⟨y, this⟩
  omega

open Classical in
/-- Elements of `Gp` commuting with `g`, fixing the first `i` base points. -/
noncomputable def Cset (Gp : Subgroup P) (g : P) (i : ℕ) : Finset P :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j

theorem mem_Cset {Gp : Subgroup P} {g : P} {i : ℕ} {y : P} :
    y ∈ Cset Gp g i ↔ y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j := by
  unfold Cset
  simp

attribute [irreducible] Cset

theorem Cset_step {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 7, ∀ p ∈ c.Ts i, dg p.1 i ∈ A i ∨ c.condK i p.1 p.2 = false ∨
      c.sub (6 - i) (i + 1) p.1 p.2 = 0)
    {i : ℕ} (hi : i < 7) :
    (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := by
  classical
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    obtain ⟨τ, hτG, p, hpT, hp1, hp2, hτfix, hτi⟩ := S.cover i hi y hyG hyfix
    have hdig : ∀ j ≤ i, app τ j = app y j := by
      intro j hj
      rcases Nat.lt_or_ge j i with hlt | hge
      · rw [hτfix j hlt, hyfix j hlt]
      · obtain rfl : j = i := by omega
        exact hτi
    rw [List.mem_toFinset]
    rcases hA i hi _ hpT with h | h | h
    · rw [dg_pr hp1 (by omega), hτi] at h
      exact h
    · have := condK_of_comm S hyG hτG hp1 hp2 hyc hi hdig
      rw [this] at h
      exact absurd h (by simp)
    · have h1 := sub_sound S (6 - i) (i + 1) (by omega) p.1 p.2 τ hτG hp1 hp2
      rw [h] at h1
      have : y ∈ Yc Gp g g (i + 1) p.1 := by
        rw [mem_Yc]
        refine ⟨hyG, hyc, fun j hj => ?_⟩
        rw [dg_pr hp1 (by omega)]
        exact hdig j (by omega)
      have h2 := Finset.card_pos.2 ⟨y, this⟩
      omega
  have hfib : ∀ a ∈ (Cset Gp g i).image (fun y => app y i),
      ((Cset Gp g i).filter fun y => app y i = a).card ≤ (Cset Gp g (i + 1)).card := by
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
          have := app_inv_app y0 j
          rwa [hy0fix j hlt] at this
        · obtain rfl : j = i := by omega
          rw [hya]
          exact app_inv_app y0 j
    · intro y1 hy1 y2 hy2 h
      simpa using h
  calc (Cset Gp g i).card ≤ (Cset Gp g (i + 1)).card * ((Cset Gp g i).image (fun y => app y i)).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset Gp g (i + 1)).card * (A i).length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ (A i).toFinset.card := Finset.card_le_card himg
          _ ≤ (A i).length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

theorem Cset_seven {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c) :
    (Cset Gp g 7).card ≤ 1 := by
  classical
  have : Cset Gp g 7 ⊆ {1} := by
    intro y hy
    rw [mem_Cset] at hy
    rw [Finset.mem_singleton]
    exact S.base y hy.1 hy.2.2
  exact le_trans (Finset.card_le_card this) (by simp)

theorem Cset_bound {Gp : Subgroup P} {g : P} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 7, ∀ p ∈ c.Ts i, dg p.1 i ∈ A i ∨ c.condK i p.1 p.2 = false ∨
      c.sub (6 - i) (i + 1) p.1 p.2 = 0) :
    (Cset Gp g 0).card ≤ (A 0).length * ((A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * ((A 5).length * (A 6).length))))) := by
  have h0 := Cset_step S A hA (i := 0) (by omega)
  have h1 := Cset_step S A hA (i := 1) (by omega)
  have h2 := Cset_step S A hA (i := 2) (by omega)
  have h3 := Cset_step S A hA (i := 3) (by omega)
  have h4 := Cset_step S A hA (i := 4) (by omega)
  have h5 := Cset_step S A hA (i := 5) (by omega)
  have h6 := Cset_step S A hA (i := 6) (by omega)
  have h7 := Cset_seven S
  have h6' : (Cset Gp g 6).card ≤ (A 6).length * (Cset Gp g 7).card := h6
  have k6 : (Cset Gp g 6).card ≤ (A 6).length := by
    have := Nat.mul_le_mul_left (A 6).length h7
    omega
  have k5 : (Cset Gp g 5).card ≤ (A 5).length * (A 6).length :=
    h5.trans (Nat.mul_le_mul_left _ k6)
  have k4 : (Cset Gp g 4).card ≤ (A 4).length * ((A 5).length * (A 6).length) :=
    h4.trans (Nat.mul_le_mul_left _ k5)
  have k3 : (Cset Gp g 3).card ≤ (A 3).length * ((A 4).length * ((A 5).length * (A 6).length)) :=
    h3.trans (Nat.mul_le_mul_left _ k4)
  have k2 : (Cset Gp g 2).card ≤
      (A 2).length * ((A 3).length * ((A 4).length * ((A 5).length * (A 6).length))) :=
    h2.trans (Nat.mul_le_mul_left _ k3)
  have k1 : (Cset Gp g 1).card ≤ (A 1).length * ((A 2).length * ((A 3).length *
      ((A 4).length * ((A 5).length * (A 6).length)))) :=
    h1.trans (Nat.mul_le_mul_left _ k2)
  exact h0.trans (Nat.mul_le_mul_left _ k1)

end CFSG.LeanEval.Ore.Co3S
