module

public import LeanEval.Ore.Sporadic.Cert
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# G2(3): kernel search for centraliser / transporter bounds

Permutations of `Fin 702` are coded by `cd` (base-702 digits).  `sub` is a depth-first search
through the stabiliser chain; its soundness (`sub_sound`) bounds the number of group elements
`y ∈ Gp` that are "good" for a pair `g, g'`, i.e. satisfy `y g = g' y`.
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.LeanEval.Ore.Sporadic

/-- The symmetric group on 702 points, the ambient permutation group of the `G₂(3)` model. -/
abbrev P702 := Perm (Fin 702)

/-- Image of a point (junk `k` if out of range). -/
@[expose] def app (x : P702) (k : ℕ) : ℕ := if h : k < 702 then (x ⟨k, h⟩).val else k

theorem app_lt (x : P702) {k : ℕ} (hk : k < 702) : app x k < 702 := by
  simp [app, hk]

theorem app_mul (x y : P702) (k : ℕ) : app (x * y) k = app x (app y k) := by
  by_cases hk : k < 702
  · have h2 : app y k < 702 := app_lt y hk
    simp [app, hk, h2]
  · simp [app, hk]

theorem app_one (k : ℕ) : app (1 : P702) k = k := by
  by_cases hk : k < 702 <;> simp [app, hk]

theorem app_inv_app (x : P702) (k : ℕ) : app x⁻¹ (app x k) = k := by
  rw [← app_mul, inv_mul_cancel, app_one]

theorem app_app_inv (x : P702) (k : ℕ) : app x (app x⁻¹ k) = k := by
  rw [← app_mul, mul_inv_cancel, app_one]

theorem eq_of_app {x y : P702} (h : ∀ k < 702, app x k = app y k) : x = y := by
  refine Equiv.ext fun i => Fin.ext ?_
  have := h i.1 i.2
  simpa [app, i.2] using this

@[expose] def dg (c k : ℕ) : ℕ := digit 702 c k

@[expose] def mc (s t : ℕ) : ℕ := mulC 702 s t

@[expose] def idC : ℕ := codeL 702 (List.range 702)

theorem dg_cd (x : P702) {k : ℕ} (hk : k < 702) : dg (cd x) k = app x k := by
  simp [dg, digit_cd x k hk, app, hk]

theorem cd_mul' (x y : P702) : cd (x * y) = mc (cd x) (cd y) := cd_mul x y

theorem cd_one : cd (1 : P702) = idC := by
  simp [cd, lp_one, idC]

/-! ### The search -/

/-- Label of the pair `(p, q)`: three bits per column in the packed row `LT[p]`. -/
@[expose] def labf (LT : List ℕ) (p q : ℕ) : ℕ := Nat.shiftRight (LT.getD p 0) (3 * q) % 8

/-- Configuration of the transversal search for `G₂(3)` acting on 702 points: labels, transversal lists, generator-power pairs and the distinguished element codes. -/
structure Cfg where
  LT : List ℕ
  Ts : ℕ → List ℕ
  GPP : List (ℕ × ℕ)
  cg : ℕ
  cg2 : ℕ

/-- Necessary condition on the images of the first `i + 1` base points: the digits of the child
node `x ∘ t` (computed lazily as `dg x (dg t j)`). -/
@[expose] def Cfg.condK (c : Cfg) (i x t : ℕ) : Bool :=
  c.GPP.all fun pr => (List.range (i + 1)).all fun k =>
    labf c.LT (dg pr.1 i) k == labf c.LT (dg pr.2 (dg x (dg t i))) (dg x (dg t k)) &&
    labf c.LT (dg pr.1 k) i == labf c.LT (dg pr.2 (dg x (dg t k))) (dg x (dg t i))

@[expose] def Cfg.leafK (c : Cfg) (x : ℕ) : Bool :=
  (List.range 3).all fun j => dg x (dg c.cg j) == dg c.cg2 (dg x j)

@[expose] def Cfg.sub (c : Cfg) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => if c.leafK x then 1 else 0
  | r + 1, i, x => ((c.Ts i).map fun t =>
      if c.condK i x t then c.sub r (i + 1) (mc x t) else 0).sum

/-! ### Semantics -/

/-- Semantic version of `condK` (for all exponents). -/
def CondP (LT : List ℕ) (g g2 y : P702) (i : ℕ) : Prop :=
  ∀ e : ℕ, ∀ k ≤ i,
    labf LT (app (g ^ e) i) k = labf LT (app (g2 ^ e) (app y i)) (app y k) ∧
    labf LT (app (g ^ e) k) i = labf LT (app (g2 ^ e) (app y k)) (app y i)

def LeafP (g g2 y : P702) : Prop := ∀ j < 3, app y (app g j) = app g2 (app y j)

def Good (LT : List ℕ) (g g2 y : P702) : Prop :=
  (∀ i < 3, CondP LT g g2 y i) ∧ LeafP g g2 y

/-- Specification linking a search configuration `c` to the group `Gp` and elements `g`, `g2`: the power table, the encoded elements, and label invariance. -/
structure Setup (Gp : Subgroup P702) (g g2 : P702) (c : Cfg) : Prop where
  GPP_spec : ∀ pr ∈ c.GPP, ∃ e : ℕ, pr = (cd (g ^ e), cd (g2 ^ e))
  cg_eq : c.cg = cd g
  cg2_eq : c.cg2 = cd g2
  lab_inv : ∀ σ ∈ Gp, ∀ p q, p < 702 → q < 702 →
    labf c.LT (app σ p) (app σ q) = labf c.LT p q
  Ts_mem : ∀ i < 3, ∀ t ∈ c.Ts i, ∃ τ ∈ Gp, cd τ = t
  cover : ∀ i < 3, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ τ ∈ Gp, cd τ ∈ c.Ts i ∧ (∀ j < i, app τ j = j) ∧ app τ i = app x i
  base : ∀ x ∈ Gp, (∀ j < 3, app x j = j) → x = 1

theorem good_of_comm {Gp : Subgroup P702} {g g2 : P702} {c : Cfg}
    (S : Setup Gp g g2 c) {y : P702} (hy : y ∈ Gp) (h : y * g = g2 * y) :
    Good c.LT g g2 y := by
  have hpow : ∀ e : ℕ, y * g ^ e = g2 ^ e * y := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← h]
  have hcomm : ∀ e : ℕ, ∀ k, app y (app (g ^ e) k) = app (g2 ^ e) (app y k) := by
    intro e k
    rw [← app_mul, ← app_mul, hpow]
  refine ⟨fun i hi e k hk => ?_, fun j hj => ?_⟩
  · have hi' : i < 702 := by omega
    have hk' : k < 702 := by omega
    have h1 := S.lab_inv y hy (app (g ^ e) i) k (app_lt _ hi') hk'
    have h2 := S.lab_inv y hy (app (g ^ e) k) i (app_lt _ hk') hi'
    rw [hcomm] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · have := hcomm 1 j
    simpa using this

/-! ### Soundness of the search -/

open Classical in
/-- Good group elements below a node. -/
noncomputable def Yc (LT : List ℕ) (Gp : Subgroup P702) (g g2 : P702) (i c' : ℕ) : Finset P702 :=
  Finset.univ.filter fun y => y ∈ Gp ∧ Good LT g g2 y ∧ ∀ j < i, dg c' j = app y j

theorem mem_Yc {LT : List ℕ} {Gp : Subgroup P702} {g g2 : P702} {i c' : ℕ} {y : P702} :
    y ∈ Yc LT Gp g g2 i c' ↔ y ∈ Gp ∧ Good LT g g2 y ∧ ∀ j < i, dg c' j = app y j := by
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

theorem leafK_of_leafP {Gp : Subgroup P702} {g g2 : P702} {c : Cfg} (S : Setup Gp g g2 c)
    {x : P702} (h : LeafP g g2 x) : c.leafK (cd x) = true := by
  unfold Cfg.leafK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro j hj
  have hj' : j < 702 := by omega
  rw [S.cg_eq, S.cg2_eq, dg_cd g hj', dg_cd x hj', dg_cd x (app_lt g hj'),
    dg_cd g2 (app_lt x hj')]
  exact h j hj

theorem condK_of_good {Gp : Subgroup P702} {g g2 : P702} {c : Cfg} (S : Setup Gp g g2 c)
    {y : P702} {i : ℕ} (hi : i < 3) (hc : CondP c.LT g g2 y i) {x t : ℕ}
    (hx : ∀ j ≤ i, dg x (dg t j) = app y j) : c.condK i x t = true := by
  unfold Cfg.condK
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro pr hpr k hk
  obtain ⟨e, rfl⟩ := S.GPP_spec pr hpr
  have hi' : i < 702 := by omega
  have hk' : k < 702 := by omega
  have h1 := hx i le_rfl
  have h2 := hx k (by omega)
  simp only
  rw [h1, h2, dg_cd _ hi', dg_cd _ hk', dg_cd _ (app_lt y hi'), dg_cd _ (app_lt y hk')]
  exact ⟨(hc e k (by omega)).1, (hc e k (by omega)).2⟩

theorem sub_sound {Gp : Subgroup P702} {g g2 : P702} {c : Cfg} (S : Setup Gp g g2 c) :
    ∀ r i : ℕ, r + i = 3 → ∀ x : P702, x ∈ Gp →
      (Yc c.LT Gp g g2 i (cd x)).card ≤ c.sub r i (cd x) := by
  intro r
  induction r with
  | zero =>
    intro i hi x hx
    obtain rfl : i = 3 := by omega
    have hsub : ∀ y ∈ Yc c.LT Gp g g2 3 (cd x), y = x := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have h1 : x⁻¹ * y = 1 := by
        apply S.base _ (Gp.mul_mem (Gp.inv_mem hx) hyG)
        intro j hj
        rw [app_mul, ← hpre j hj, dg_cd x (by omega), app_inv_app]
      exact (inv_mul_eq_one.1 h1).symm
    by_cases hl : c.leafK (cd x) = true
    · have h1 : c.sub 0 3 (cd x) = 1 := by simp [Cfg.sub, hl]
      rw [h1]
      calc (Yc c.LT Gp g g2 3 (cd x)).card ≤ ({x} : Finset P702).card :=
            Finset.card_le_card (fun y hy => Finset.mem_singleton.2 (hsub y hy))
        _ = 1 := Finset.card_singleton x
    · have h1 : c.sub 0 3 (cd x) = 0 := by simp [Cfg.sub, hl]
      have hempty : Yc c.LT Gp g g2 3 (cd x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyx := hsub y hy
        subst hyx
        rw [mem_Yc] at hy
        exact hl (leafK_of_leafP S hy.2.1.2)
      rw [hempty, h1]; simp
  | succ r ih =>
    intro i hi x hx
    have hi3 : i < 3 := by omega
    let F : ℕ → Finset P702 := fun t =>
      if c.condK i (cd x) t = true then Yc c.LT Gp g g2 (i + 1) (mc (cd x) t) else ∅
    have hcov : ∀ y ∈ Yc c.LT Gp g g2 i (cd x), ∃ t ∈ c.Ts i, y ∈ F t := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have hfix : ∀ j < i, app (x⁻¹ * y) j = j := by
        intro j hj
        rw [app_mul, ← hpre j hj, dg_cd x (by omega), app_inv_app]
      obtain ⟨τ, hτG, hτT, hτfix, hτi⟩ := S.cover i hi3 (x⁻¹ * y)
        (Gp.mul_mem (Gp.inv_mem hx) hyG) hfix
      refine ⟨cd τ, hτT, ?_⟩
      have hdig : ∀ j ≤ i, dg (mc (cd x) (cd τ)) j = app y j := by
        intro j hj
        rw [← cd_mul', dg_cd _ (by omega), app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hτfix j hlt, ← hpre j hlt, dg_cd x (by omega)]
        · obtain rfl : j = i := by omega
          rw [hτi, ← app_mul, mul_inv_cancel_left]
      have hcond := condK_of_good S hi3 (hgood.1 i hi3) (x := cd x) (t := cd τ) (fun j hj => by
        rw [dg_cd τ (by omega), dg_cd x (app_lt τ (by omega)), ← app_mul]
        rw [← dg_cd (x * τ) (by omega), cd_mul']
        exact hdig j hj)
      simp only [F, hcond, if_true]
      rw [mem_Yc]
      exact ⟨hyG, hgood, fun j hj => hdig j (by omega)⟩
    refine le_trans (card_le_sum_of_cover (c.Ts i) F _ hcov) ?_
    unfold Cfg.sub
    refine list_sum_le_sum _ _ _ fun t ht => ?_
    by_cases hc : c.condK i (cd x) t = true
    · simp only [F, hc, if_true]
      obtain ⟨τ, hτ, rfl⟩ := S.Ts_mem i hi3 t ht
      rw [← cd_mul']
      exact ih (i + 1) (by omega) (x * τ) (Gp.mul_mem hx hτ)
    · simp [F, hc]

theorem no_transporter {Gp : Subgroup P702} {g g2 : P702} {c : Cfg} (S : Setup Gp g g2 c)
    (h : c.sub 3 0 idC = 0) : ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have h1 := sub_sound S 3 0 rfl 1 Gp.one_mem
  rw [cd_one, h] at h1
  have : y ∈ Yc c.LT Gp g g2 0 idC := by
    rw [mem_Yc]
    exact ⟨hyG, good_of_comm S hyG hy, fun j hj => absurd hj (by omega)⟩
  have h2 := Finset.card_pos.2 ⟨y, this⟩
  omega

open Classical in
/-- Elements of `Gp` commuting with `g`, fixing the first `i` base points. -/
noncomputable def Cset (Gp : Subgroup P702) (g : P702) (i : ℕ) : Finset P702 :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j

theorem mem_Cset {Gp : Subgroup P702} {g : P702} {i : ℕ} {y : P702} :
    y ∈ Cset Gp g i ↔ y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j := by
  unfold Cset
  simp

attribute [irreducible] Cset

theorem Cset_step {Gp : Subgroup P702} {g : P702} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ t ∈ c.Ts i, dg t i ∈ A i ∨ c.condK i idC t = false ∨ c.sub (2 - i) (i + 1) t = 0)
    {i : ℕ} (hi : i < 3) :
    (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := by
  classical
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    obtain ⟨τ, hτG, hτT, hτfix, hτi⟩ := S.cover i hi y hyG hyfix
    have hgood := good_of_comm S hyG hyc
    have hdig : ∀ j ≤ i, dg (cd τ) j = app y j := by
      intro j hj
      rw [dg_cd _ (by omega)]
      rcases Nat.lt_or_ge j i with hlt | hge
      · rw [hτfix j hlt, hyfix j hlt]
      · obtain rfl : j = i := by omega
        exact hτi
    rw [List.mem_toFinset]
    rcases hA i hi (cd τ) hτT with h | h | h
    · rw [hdig i le_rfl] at h
      exact h
    · have := condK_of_good S hi (hgood.1 i hi) (x := idC) (t := cd τ) (fun j hj => by
        rw [← cd_one, dg_cd τ (by omega), dg_cd _ (app_lt τ (by omega)), app_one]
        rw [← dg_cd τ (by omega)]
        exact hdig j hj)
      rw [this] at h
      exact absurd h (by simp)
    · have h1 := sub_sound S (2 - i) (i + 1) (by omega) τ hτG
      rw [h] at h1
      have : y ∈ Yc c.LT Gp g g (i + 1) (cd τ) := by
        rw [mem_Yc]
        exact ⟨hyG, hgood, fun j hj => hdig j (by omega)⟩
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

theorem Cset_three {Gp : Subgroup P702} {g : P702} {c : Cfg} (S : Setup Gp g g c) :
    (Cset Gp g 3).card ≤ 1 := by
  classical
  have : Cset Gp g 3 ⊆ {1} := by
    intro y hy
    rw [mem_Cset] at hy
    rw [Finset.mem_singleton]
    exact S.base y hy.1 hy.2.2
  exact le_trans (Finset.card_le_card this) (by simp)

theorem Cset_bound {Gp : Subgroup P702} {g : P702} {c : Cfg} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ t ∈ c.Ts i, dg t i ∈ A i ∨ c.condK i idC t = false ∨ c.sub (2 - i) (i + 1) t = 0) :
    (Cset Gp g 0).card ≤ (A 0).length * ((A 1).length * (A 2).length) := by
  have h0 := Cset_step S A hA (i := 0) (by omega)
  have h1 := Cset_step S A hA (i := 1) (by omega)
  have h2 := Cset_step S A hA (i := 2) (by omega)
  have h3 := Cset_three S
  have k2 : (Cset Gp g 2).card ≤ (A 2).length := by
    have := Nat.mul_le_mul_left (A 2).length h3
    simpa using h2.trans this
  have k1 : (Cset Gp g 1).card ≤ (A 1).length * (A 2).length := h1.trans (Nat.mul_le_mul_left _ k2)
  exact h0.trans (Nat.mul_le_mul_left _ k1)

end CFSG.LeanEval.Ore.G2S
