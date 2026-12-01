module

public import LeanEval.Ore.Sporadic.CertKitBig.Good

/-!
# CertKitBig: soundness of the search (`sub_sound`, `no_transporter`)
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-! ### Soundness of the search -/

open Classical in
/-- Good group elements below a node. -/
noncomputable def Yc (E : Enc n X) (m s : ℕ) (L : ℕ → ℕ → ℕ) (Gp : Subgroup (P n)) (g g2 : P n)
    (i : ℕ) (c' : X) : Finset (P n) :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, E.dg c' j = app y j

/-- Membership in `Yc`: transporters `y ∈ Gp` (with `y g = g2 y`) agreeing with the element coded by `c'` below `i`. -/
theorem mem_Yc {E : Enc n X} {s : ℕ} {L : ℕ → ℕ → ℕ} {Gp : Subgroup (P n)} {g g2 : P n} {i : ℕ} {c' : X}
    {y : P n} :
    y ∈ Yc E m s L Gp g g2 i c' ↔ y ∈ Gp ∧ y * g = g2 * y ∧ ∀ j < i, E.dg c' j = app y j := by
  unfold Yc
  simp

attribute [irreducible] Yc

/-- Termwise comparison of list sums. -/
theorem list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

/-- A finite set covered by the images `F t` (`t ∈ L`) has at most `Σ |F t|` elements. -/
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

/-- A leaf-compatible element passes the Boolean `leafK` test. -/
theorem leafK_of_leafP {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X} (S : Setup Gp g g2 c)
    {x : P n} {xc : X} (hx : c.E.PR xc x) (h : LeafP m g g2 x) : c.leafK xc = true := by
  have hmn := S.hmn
  unfold Cfg.leafK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro j hj
  have hj' : j < n := by omega
  rw [c.E.dg_pr S.cg_pr hj', c.E.dg_pr hx hj', c.E.dg_pr hx (app_lt g hj'),
    c.E.dg_pr S.cg2_pr (app_lt x hj')]
  exact h j hj

/-- `getD` commutes with mapping a function on in-range indices. -/
theorem getD_map_of_lt {α : Type*} (f : ℕ → ℕ) (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k 0 = f (l.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk]
  rfl

/-- `(List.range N).getD k 0 = k` for `k < N`. -/
theorem getD_range' {N k : ℕ} (hk : k < N) : (List.range N).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hk]; rfl

/-- The exponent loop succeeds on a good transporter. -/
theorem loopE_true {c : Cfg n m X} {g g2 : P n} (hcg : c.E.PR c.cg g) (hcg2 : c.E.PR c.cg2 g2)
    {y : P n} {i : ℕ} (hi : i < n) (hC : CondP c.lab g g2 y i) (ys : List ℕ)
    (hys : ∀ k ≤ i, ys.getD k 0 = app y k) :
    ∀ e e0 : ℕ, ∀ gk hk : List ℕ, gk.length = i + 1 → hk.length = i + 1 →
      (∀ k ≤ i, gk.getD k 0 = app (g ^ e0) k) →
      (∀ k ≤ i, hk.getD k 0 = app (g2 ^ e0) (app y k)) → c.loopE i ys e gk hk = true := by
  intro e
  induction e with
  | zero => intro e0 gk hk _ _ _ _; simp [Cfg.loopE]
  | succ e ih =>
    intro e0 gk hk hgl hhl hg hh
    unfold Cfg.loopE
    rw [Bool.and_eq_true]
    refine ⟨?_, ih (e0 + 1) _ _ (by simp [hgl]) (by simp [hhl]) (fun k hk' => ?_) (fun k hk' => ?_)⟩
    · unfold Cfg.chk
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      intro k hk'
      have hk1 : k ≤ i := by omega
      rw [hg i le_rfl, hh i le_rfl, hg k hk1, hh k hk1, hys i le_rfl, hys k hk1]
      exact ⟨(hC e0 k hk1).1, (hC e0 k hk1).2⟩
    · have hk1 : k ≤ i := by omega
      rw [getD_map_of_lt (α := ℕ) _ _ (by omega), hg k hk1,
        c.E.dg_pr hcg (app_lt _ (by omega)), ← app_mul, pow_succ']
    · have hk1 : k ≤ i := by omega
      rw [getD_map_of_lt (α := ℕ) _ _ (by omega), hh k hk1,
        c.E.dg_pr hcg2 (app_lt _ (app_lt _ (by omega))), ← app_mul, pow_succ']

/-- A good transporter passes the Boolean `condK` test at level `i`. -/
theorem condK_of_good {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X} (S : Setup Gp g g2 c)
    {y : P n} {i : ℕ} (hi : i < m) (hc : CondP c.lab g g2 y i) (hf : FixP c.FXs c.lab g g2 y i)
    {x t : X} (hx : ∀ j ≤ i, c.E.dg x (c.E.dg t j) = app y j) : c.condK i x t = true := by
  have hmn := S.hmn
  have hi' : i < n := by omega
  unfold Cfg.condK
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun fp hfp => ?_, ?_⟩
  · obtain ⟨e, hn1, hn2, hl1, hl2, hi1, hi2⟩ := S.FX_spec fp hfp
    have h := hf e
    unfold Cfg.hs
    rw [hx i le_rfl]
    rw [← List.sum_toFinset (fun a => 2 ^ (c.FXs * c.lab a (app y i))) hn2,
      ← List.sum_toFinset (fun a => 2 ^ (c.FXs * c.lab a i)) hn1]
    have e1 : fp.2.toFinset = (Finset.range n).filter (fun z => app (g2 ^ e) z = z) := by
      ext z
      rw [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hz; exact ⟨hl2 z hz, (hi2 z (hl2 z hz)).1 hz⟩
      · rintro ⟨hz, hz2⟩; exact (hi2 z hz).2 hz2
    have e2 : fp.1.toFinset = (Finset.range n).filter (fun z => app (g ^ e) z = z) := by
      ext z
      rw [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hz; exact ⟨hl1 z hz, (hi1 z (hl1 z hz)).1 hz⟩
      · rintro ⟨hz, hz2⟩; exact (hi1 z hz).2 hz2
    rw [e1, e2]
    exact h
  · refine loopE_true S.cg_pr S.cg2_pr hi' hc _ ?_ c.ord 0 _ _ (by simp) (by simp) ?_ ?_
    · intro k hk
      rw [getD_map_of_lt (α := ℕ) _ _ (by simp; omega), getD_range' (by omega)]
      exact hx k hk
    · intro k hk
      rw [getD_range' (by omega), pow_zero, app_one]
    · intro k hk
      rw [getD_map_of_lt (α := ℕ) _ _ (by simp; omega), getD_range' (by omega), pow_zero, app_one]
      exact hx k hk

/-- Soundness of the search: the number of transporters in `Yc` is bounded by the computed count `c.sub r i`. -/
theorem sub_sound {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X} (S : Setup Gp g g2 c) :
    ∀ r i : ℕ, r + i = m → ∀ (x : P n) (xc : X), c.E.PR xc x → x ∈ Gp →
      (Yc c.E m c.FXs c.lab Gp g g2 i xc).card ≤ c.sub r i xc := by
  have hmn := S.hmn
  intro r
  induction r with
  | zero =>
    intro i hi x xc hxc hx
    have him : m = i := by omega
    subst him
    have hsub : ∀ y ∈ Yc c.E m c.FXs c.lab Gp g g2 m xc, y = x := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hyc, hpre⟩ := hy
      have h1 : x⁻¹ * y = 1 := by
        apply S.base _ (Gp.mul_mem (Gp.inv_mem hx) hyG)
        intro j hj
        rw [app_mul, ← hpre j hj, c.E.dg_pr hxc (by omega), app_inv_app]
      exact (inv_mul_eq_one.1 h1).symm
    by_cases hl : c.leafK xc = true
    · have h1 : c.sub 0 m xc = 1 := by simp [Cfg.sub, hl]
      rw [h1]
      calc (Yc c.E m c.FXs c.lab Gp g g2 m xc).card ≤ ({x} : Finset (P n)).card :=
            Finset.card_le_card (fun y hy => Finset.mem_singleton.2 (hsub y hy))
        _ = 1 := Finset.card_singleton x
    · have h1 : c.sub 0 m xc = 0 := by simp [Cfg.sub, hl]
      have hempty : Yc c.E m c.FXs c.lab Gp g g2 m xc = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyx := hsub y hy
        subst hyx
        rw [mem_Yc] at hy
        exact hl (leafK_of_leafP S hxc (good_of_comm S hy.1 hy.2.1).2)
      rw [hempty, h1]; simp
  | succ r ih =>
    intro i hi x xc hxc hx
    have hi6 : i < m := by omega
    let F : X → Finset (P n) := fun t =>
      if c.condK i xc t = true then Yc c.E m c.FXs c.lab Gp g g2 (i + 1) (c.E.mc xc t) else ∅
    have hcov : ∀ y ∈ Yc c.E m c.FXs c.lab Gp g g2 i xc, ∃ t ∈ c.Ts i xc, y ∈ F t := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hyc, hpre⟩ := hy
      have hagree : ∀ j < i, app y j = app x j := fun j hj => by
        rw [← hpre j hj, c.E.dg_pr hxc (by omega)]
      obtain ⟨τ, hτG, t, hτT, hτpr, hτfix, hτi⟩ := S.cover i hi6 x hx xc hxc y hyG hyc hagree
      refine ⟨t, hτT, ?_⟩
      have hdig' : ∀ j ≤ i, c.E.dg xc (c.E.dg t j) = app y j := by
        intro j hj
        rw [c.E.dg_pr hτpr (by omega), c.E.dg_pr hxc (app_lt τ (by omega))]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hτfix j hlt, ← hpre j hlt, c.E.dg_pr hxc (by omega)]
        · obtain rfl : j = i := by omega
          rw [hτi, ← app_mul, mul_inv_cancel_left]
      have hdig : ∀ j ≤ i, c.E.dg (c.E.mc xc t) j = app y j := by
        intro j hj
        have h := hdig' j hj
        rw [c.E.dg_pr hτpr (by omega), c.E.dg_pr hxc (app_lt τ (by omega))] at h
        rw [c.E.dg_pr (c.E.mc_pr hxc hτpr) (by omega), app_mul]
        exact h
      have hgood := good_of_comm S hyG hyc
      have hcond := condK_of_good S hi6 (hgood.1 i hi6).1 (hgood.1 i hi6).2 hdig'
      simp only [F, hcond, if_true]
      rw [mem_Yc]
      exact ⟨hyG, hyc, fun j hj => hdig j (by omega)⟩
    refine le_trans (card_le_sum_of_cover (c.Ts i xc) F _ hcov) ?_
    unfold Cfg.sub
    refine list_sum_le_sum _ _ _ fun t ht => ?_
    by_cases hc : c.condK i xc t = true
    · simp only [F, hc, if_true]
      obtain ⟨τ, hτ, hτpr⟩ := S.Ts_mem i hi6 xc t ht
      exact ih (i + 1) (by omega) (x * τ) (c.E.mc xc t) (c.E.mc_pr hxc hτpr) (Gp.mul_mem hx hτ)
    · simp [F, hc]

/-- If the search count at the root is `0`, `g` and `g2` are not conjugate in `Gp`. -/
theorem no_transporter {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X} (S : Setup Gp g g2 c)
    (h : c.sub m 0 c.E.idC = 0) : ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have h1 := sub_sound S m 0 rfl 1 c.E.idC c.E.idC_pr Gp.one_mem
  rw [h] at h1
  have : y ∈ Yc c.E m c.FXs c.lab Gp g g2 0 c.E.idC := by
    rw [mem_Yc]
    exact ⟨hyG, hy, fun j hj => absurd hj (by omega)⟩
  have h2 := Finset.card_pos.2 ⟨y, this⟩
  omega
end CFSG.LeanEval.Ore.CertKitBig
