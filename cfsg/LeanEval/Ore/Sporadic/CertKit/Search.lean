module

public import LeanEval.Ore.Sporadic.Cert
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# CertKit: kernel search for centraliser / transporter bounds

`n` points, base `0, …, m-1`.  Permutations of `Fin n` are handled through an *encoding*
`Enc n` (codes are natural numbers; `E.PR x σ` says that `x` codes `σ`): `Enc.digit` (base-`n`
digits) is defined here, the packed-bit encoding of the corpus is in `Pack.lean`.
`Cfg.sub` is a depth-first search through the stabiliser chain; `sub_sound` bounds the number of
group elements `y ∈ Gp` that are "good" for a pair `g, g'` (those with `y g = g' y`), and
`Cset_bound` / `no_transporter` turn it into centraliser bounds / non-conjugacy.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {n m : ℕ}

/-- Permutations of `Fin n`, the ambient group of the certificate kit. -/
abbrev P (n : ℕ) := Perm (Fin n)

/-- Image of a point (junk `k` if out of range). -/
@[expose] def app (x : P n) (k : ℕ) : ℕ := if h : k < n then (x ⟨k, h⟩).val else k

/-- `app x k < n` for `k < n`. -/
theorem app_lt (x : P n) {k : ℕ} (hk : k < n) : app x k < n := by
  simp [app, hk]

/-- `app` is multiplicative: `app (x * y) k = app x (app y k)`. -/
theorem app_mul (x y : P n) (k : ℕ) : app (x * y) k = app x (app y k) := by
  by_cases hk : k < n
  · have h2 : app y k < n := app_lt y hk
    simp [app, hk, h2]
  · simp [app, hk]

/-- `app 1 k = k`. -/
theorem app_one (k : ℕ) : app (1 : P n) k = k := by
  by_cases hk : k < n <;> simp [app, hk]

/-- `app x⁻¹ (app x k) = k`. -/
theorem app_inv_app (x : P n) (k : ℕ) : app x⁻¹ (app x k) = k := by
  rw [← app_mul, inv_mul_cancel, app_one]

/-- `app x (app x⁻¹ k) = k`. -/
theorem app_app_inv (x : P n) (k : ℕ) : app x (app x⁻¹ k) = k := by
  rw [← app_mul, mul_inv_cancel, app_one]

/-- Permutations of `Fin n` agreeing under `app` on `k < n` are equal. -/
theorem eq_of_app {x y : P n} (h : ∀ k < n, app x k = app y k) : x = y := by
  refine Equiv.ext fun i => Fin.ext ?_
  have := h i.1 i.2
  simpa [app, i.2] using this

/-- An encoding of permutations of `Fin n` by natural numbers, with digit extraction and
composition computed on codes. -/
structure Enc (n : ℕ) where
  dg : ℕ → ℕ → ℕ
  mc : ℕ → ℕ → ℕ
  idC : ℕ
  PR : ℕ → P n → Prop
  dg_pr : ∀ {x σ}, PR x σ → ∀ {k}, k < n → dg x k = app σ k
  mc_pr : ∀ {x y σ τ}, PR x σ → PR y τ → PR (mc x y) (σ * τ)
  idC_pr : PR idC 1
  pr_unique : ∀ {x σ τ}, PR x σ → PR x τ → σ = τ

/-- Base-`n` digit codes (`cd`). -/
@[expose] def Enc.digit (n : ℕ) : Enc n where
  dg := CFSG.LeanEval.Ore.Sporadic.digit n
  mc := mulC n
  idC := codeL n (List.range n)
  PR x σ := x = cd σ
  dg_pr := by
    rintro x σ rfl k hk
    simp [digit_cd σ k hk, app, hk]
  mc_pr := by
    rintro x y σ τ rfl rfl
    exact (cd_mul σ τ).symm
  idC_pr := by
    show _ = cd (1 : P n)
    simp [cd, lp_one]
  pr_unique := by
    rintro x σ τ rfl h
    exact cd_injective h

/-- The digit encoding relates a code `x` to `σ` iff `x = cd σ`. -/
theorem Enc.digit_PR {n : ℕ} {x : ℕ} {σ : P n} : (Enc.digit n).PR x σ ↔ x = cd σ := Iff.rfl

/-- Trivial uniqueness lemma for codes (`x = y → True`). -/
theorem Enc.pr_inj {n : ℕ} (E : Enc n) {x y : ℕ} {σ : P n} (hx : E.PR x σ) (hy : E.PR y σ) :
    x = y → True := fun _ => trivial

/-! ### The search -/

/-- Label of the pair `(p, q)`: `b` bits per pair in the packed number `LT`. -/
@[expose] def labf (n b LT p q : ℕ) : ℕ := Nat.shiftRight LT (b * (n * p + q)) % 2 ^ b

/-- Configuration of the stabiliser-chain search for a conjugator between `g` and `g2` in a permutation group on `n` points: the encoding `E`, the packed label table (`LB` bits per label, packed number `LT`), the transversal code lists `Ts i`, the power pairs `GPP`, codes `cg`, `cg2` of `g`, `g2`, and fixed-point data `FX`. -/
structure Cfg (n m : ℕ) where
  E : Enc n
  LB : ℕ
  LT : ℕ
  Ts : ℕ → List ℕ
  GPP : List (ℕ × ℕ)
  cg : ℕ
  cg2 : ℕ
  /-- Fixed-point sets of powers `(Fix g^e, Fix g2^e)` for the profile pruning. -/
  FX : List (List ℕ × List ℕ)
  /-- Bits per label in the profile power sums (counts must be `< 2 ^ FXs`). -/
  FXs : ℕ

/-- The label of the pair `(p, q)` of the configuration's packed table. -/
@[expose] def Cfg.lab (c : Cfg n m) (p q : ℕ) : ℕ := labf n c.LB c.LT p q

/-- Label profile of a point list seen from the point `q`. -/
@[expose] def Cfg.hs (c : Cfg n m) (l : List ℕ) (q : ℕ) : ℕ :=
  (l.map fun z => 2 ^ (c.FXs * c.lab z q)).sum

/-- Necessary condition on the images of the first `i + 1` base points: the digits of the child
node `x ∘ t` (computed lazily as `dg x (dg t j)`). -/
@[expose] def Cfg.condK (c : Cfg n m) (i x t : ℕ) : Bool :=
  (c.FX.all fun fp => c.hs fp.2 (c.E.dg x (c.E.dg t i)) == c.hs fp.1 i) &&
  c.GPP.all fun pr => (List.range (i + 1)).all fun k =>
    c.lab (c.E.dg pr.1 i) k ==
      c.lab (c.E.dg pr.2 (c.E.dg x (c.E.dg t i))) (c.E.dg x (c.E.dg t k)) &&
    c.lab (c.E.dg pr.1 k) i ==
      c.lab (c.E.dg pr.2 (c.E.dg x (c.E.dg t k))) (c.E.dg x (c.E.dg t i))

/-- Leaf test: the element coded by `x` conjugates `g` to `g2` on the first `m` points. -/
@[expose] def Cfg.leafK (c : Cfg n m) (x : ℕ) : Bool :=
  (List.range m).all fun j => c.E.dg x (c.E.dg c.cg j) == c.E.dg c.cg2 (c.E.dg x j)

/-- Count of leaves of the search tree below the node `x` at level `i` that pass `condK` and `leafK`; `r` is the remaining depth. -/
@[expose] def Cfg.sub (c : Cfg n m) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => if c.leafK x then 1 else 0
  | r + 1, i, x => ((c.Ts i).map fun t =>
      if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0).sum

/-! ### Semantics -/

/-- Semantic version of `condK` (for all exponents); `L` is the `G`-invariant labelling. -/
def CondP (L : ℕ → ℕ → ℕ) (g g2 y : P n) (i : ℕ) : Prop :=
  ∀ e : ℕ, ∀ k ≤ i,
    L (app (g ^ e) i) k = L (app (g2 ^ e) (app y i)) (app y k) ∧
    L (app (g ^ e) k) i = L (app (g2 ^ e) (app y k)) (app y i)

/-- Semantic version of the fixed-point profile condition at base point `i`. -/
def FixP (s : ℕ) (L : ℕ → ℕ → ℕ) (g g2 y : P n) (i : ℕ) : Prop :=
  ∀ e : ℕ, ∑ z ∈ (Finset.range n).filter (fun z => app (g2 ^ e) z = z), 2 ^ (s * L z (app y i)) =
    ∑ z ∈ (Finset.range n).filter (fun z => app (g ^ e) z = z), 2 ^ (s * L z i)

/-- `y` conjugates `g` to `g2` on the first `m` points. -/
def LeafP (m : ℕ) (g g2 y : P n) : Prop := ∀ j < m, app y (app g j) = app g2 (app y j)

/-- `y` is good for `(g, g2)`: it satisfies the label and fixed-point-profile conditions at each base point and conjugates `g` to `g2` on the first `m` points. -/
@[expose] def Good (m s : ℕ) (L : ℕ → ℕ → ℕ) (g g2 y : P n) : Prop :=
  (∀ i < m, CondP L g g2 y i ∧ FixP s L g g2 y i) ∧ LeafP m g g2 y

/-- Semantic hypotheses on a search configuration for `(g, g2)` in `Gp`: the power pairs and fixed-point data are genuine, the labels are `Gp`-invariant, the transversals `Ts` lie in `Gp` and cover every coset level, and the base `0..m-1` is a base of `Gp`. -/
structure Setup (Gp : Subgroup (P n)) (g g2 : P n) (c : Cfg n m) : Prop where
  hmn : m ≤ n
  GPP_spec : ∀ pr ∈ c.GPP, ∃ e : ℕ, c.E.PR pr.1 (g ^ e) ∧ c.E.PR pr.2 (g2 ^ e)
  FX_spec : ∀ fp ∈ c.FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < n) ∧
    (∀ y ∈ fp.2, y < n) ∧ (∀ y < n, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
    (∀ y < n, (y ∈ fp.2 ↔ app (g2 ^ e) y = y))
  cg_pr : c.E.PR c.cg g
  cg2_pr : c.E.PR c.cg2 g2
  lab_inv : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → c.lab (app σ p) (app σ q) = c.lab p q
  Ts_mem : ∀ i < m, ∀ t ∈ c.Ts i, ∃ τ ∈ Gp, c.E.PR t τ
  cover : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ τ ∈ Gp, ∃ t ∈ c.Ts i, c.E.PR t τ ∧ (∀ j < i, app τ j = j) ∧ app τ i = app x i
  base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1

/-- A transporter `y ∈ Gp` with `y g = g2 y` satisfies the `Good` conditions (labels and fixed points are respected). -/
theorem good_of_comm {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m}
    (S : Setup Gp g g2 c) {y : P n} (hy : y ∈ Gp) (h : y * g = g2 * y) :
    Good m c.FXs c.lab g g2 y := by
  have hmn := S.hmn
  have hpow : ∀ e : ℕ, y * g ^ e = g2 ^ e * y := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← h]
  have hcomm : ∀ e : ℕ, ∀ k, app y (app (g ^ e) k) = app (g2 ^ e) (app y k) := by
    intro e k
    rw [← app_mul, ← app_mul, hpow]
  have hpow' : ∀ e : ℕ, g ^ e * y⁻¹ = y⁻¹ * g2 ^ e := by
    intro e
    calc g ^ e * y⁻¹ = y⁻¹ * (y * g ^ e) * y⁻¹ := by group
      _ = y⁻¹ * (g2 ^ e * y) * y⁻¹ := by rw [hpow e]
      _ = y⁻¹ * g2 ^ e := by group
  refine ⟨fun i hi => ⟨fun e k hk => ?_, fun e => ?_⟩, fun j hj => ?_⟩
  · have hi' : i < n := by omega
    have hk' : k < n := by omega
    have h1 := S.lab_inv y hy (app (g ^ e) i) k (app_lt _ hi') hk'
    have h2 := S.lab_inv y hy (app (g ^ e) k) i (app_lt _ hk') hi'
    rw [hcomm] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · have hi' : i < n := by omega
    refine Finset.sum_nbij' (fun z => app y⁻¹ z) (fun z => app y z) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨app_lt _ ha.1, ?_⟩
      have := congrArg (fun w => app w a) (hpow' e)
      simp only [app_mul] at this
      rw [this, ha.2]
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz ⊢
      refine ⟨app_lt _ hz.1, ?_⟩
      have := congrArg (fun w => app w z) (hpow e)
      simp only [app_mul] at this
      rw [← this, hz.2]
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      exact app_app_inv y a
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz
      exact app_inv_app y z
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have := S.lab_inv y hy (app y⁻¹ a) i (app_lt _ ha.1) hi'
      rw [app_app_inv] at this
      rw [this]
  · have := hcomm 1 j
    simpa using this

/-! ### Soundness of the search -/

open Classical in
/-- Good group elements below a node. -/
noncomputable def Yc (E : Enc n) (m s : ℕ) (L : ℕ → ℕ → ℕ) (Gp : Subgroup (P n)) (g g2 : P n)
    (i c' : ℕ) : Finset (P n) :=
  Finset.univ.filter fun y => y ∈ Gp ∧ Good m s L g g2 y ∧ ∀ j < i, E.dg c' j = app y j

/-- Membership in `Yc`: `y ∈ Gp`, good, and agreeing with the code `c'` below level `i`. -/
theorem mem_Yc {E : Enc n} {s : ℕ} {L : ℕ → ℕ → ℕ} {Gp : Subgroup (P n)} {g g2 : P n} {i c' : ℕ}
    {y : P n} :
    y ∈ Yc E m s L Gp g g2 i c' ↔ y ∈ Gp ∧ Good m s L g g2 y ∧ ∀ j < i, E.dg c' j = app y j := by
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
theorem leafK_of_leafP {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m} (S : Setup Gp g g2 c)
    {x : P n} {xc : ℕ} (hx : c.E.PR xc x) (h : LeafP m g g2 x) : c.leafK xc = true := by
  have hmn := S.hmn
  unfold Cfg.leafK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro j hj
  have hj' : j < n := by omega
  rw [c.E.dg_pr S.cg_pr hj', c.E.dg_pr hx hj', c.E.dg_pr hx (app_lt g hj'),
    c.E.dg_pr S.cg2_pr (app_lt x hj')]
  exact h j hj

/-- A good transporter passes the Boolean `condK` test at level `i`. -/
theorem condK_of_good {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m} (S : Setup Gp g g2 c)
    {y : P n} {i : ℕ} (hi : i < m) (hc : CondP c.lab g g2 y i) (hf : FixP c.FXs c.lab g g2 y i)
    {x t : ℕ} (hx : ∀ j ≤ i, c.E.dg x (c.E.dg t j) = app y j) : c.condK i x t = true := by
  have hmn := S.hmn
  have hi' : i < n := by omega
  unfold Cfg.condK
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun fp hfp => ?_, fun pr hpr k hk => ?_⟩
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
  · obtain ⟨e, h1', h2'⟩ := S.GPP_spec pr hpr
    have hk' : k < n := by omega
    have h1 := hx i le_rfl
    have h2 := hx k (by omega)
    rw [h1, h2, c.E.dg_pr h1' hi', c.E.dg_pr h1' hk', c.E.dg_pr h2' (app_lt y hi'),
      c.E.dg_pr h2' (app_lt y hk')]
    exact ⟨(hc e k (by omega)).1, (hc e k (by omega)).2⟩

/-- Soundness of the search: the number of transporters in `Yc` is bounded by the computed count `c.sub r i`. -/
theorem sub_sound {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m} (S : Setup Gp g g2 c) :
    ∀ r i : ℕ, r + i = m → ∀ (x : P n) (xc : ℕ), c.E.PR xc x → x ∈ Gp →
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
      obtain ⟨hyG, hgood, hpre⟩ := hy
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
        exact hl (leafK_of_leafP S hxc hy.2.1.2)
      rw [hempty, h1]; simp
  | succ r ih =>
    intro i hi x xc hxc hx
    have hi6 : i < m := by omega
    let F : ℕ → Finset (P n) := fun t =>
      if c.condK i xc t = true then Yc c.E m c.FXs c.lab Gp g g2 (i + 1) (c.E.mc xc t) else ∅
    have hcov : ∀ y ∈ Yc c.E m c.FXs c.lab Gp g g2 i xc, ∃ t ∈ c.Ts i, y ∈ F t := by
      intro y hy
      rw [mem_Yc] at hy
      obtain ⟨hyG, hgood, hpre⟩ := hy
      have hfix : ∀ j < i, app (x⁻¹ * y) j = j := by
        intro j hj
        rw [app_mul, ← hpre j hj, c.E.dg_pr hxc (by omega), app_inv_app]
      obtain ⟨τ, hτG, t, hτT, hτpr, hτfix, hτi⟩ := S.cover i hi6 (x⁻¹ * y)
        (Gp.mul_mem (Gp.inv_mem hx) hyG) hfix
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
      have hcond := condK_of_good S hi6 (hgood.1 i hi6).1 (hgood.1 i hi6).2 hdig'
      simp only [F, hcond, if_true]
      rw [mem_Yc]
      exact ⟨hyG, hgood, fun j hj => hdig j (by omega)⟩
    refine le_trans (card_le_sum_of_cover (c.Ts i) F _ hcov) ?_
    unfold Cfg.sub
    refine list_sum_le_sum _ _ _ fun t ht => ?_
    by_cases hc : c.condK i xc t = true
    · simp only [F, hc, if_true]
      obtain ⟨τ, hτ, hτpr⟩ := S.Ts_mem i hi6 t ht
      exact ih (i + 1) (by omega) (x * τ) (c.E.mc xc t) (c.E.mc_pr hxc hτpr) (Gp.mul_mem hx hτ)
    · simp [F, hc]

/-- If the search count at the root is `0`, `g` and `g2` are not conjugate in `Gp`. -/
theorem no_transporter {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m} (S : Setup Gp g g2 c)
    (h : c.sub m 0 c.E.idC = 0) : ¬ ∃ y ∈ Gp, y * g = g2 * y := by
  rintro ⟨y, hyG, hy⟩
  have h1 := sub_sound S m 0 rfl 1 c.E.idC c.E.idC_pr Gp.one_mem
  rw [h] at h1
  have : y ∈ Yc c.E m c.FXs c.lab Gp g g2 0 c.E.idC := by
    rw [mem_Yc]
    exact ⟨hyG, good_of_comm S hyG hy, fun j hj => absurd hj (by omega)⟩
  have h2 := Finset.card_pos.2 ⟨y, this⟩
  omega

open Classical in
/-- Elements of `Gp` commuting with `g`, fixing the first `i` base points. -/
noncomputable def Cset (Gp : Subgroup (P n)) (g : P n) (i : ℕ) : Finset (P n) :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j

/-- Membership in the centraliser stabiliser chain `Cset Gp g i`: centralises `g` and fixes the points `< i`. -/
theorem mem_Cset {Gp : Subgroup (P n)} {g : P n} {i : ℕ} {y : P n} :
    y ∈ Cset Gp g i ↔ y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j := by
  unfold Cset
  simp

attribute [irreducible] Cset

/-- One descent step for `Cset` along the transversal data. -/
theorem Cset_step {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0)
    {i : ℕ} (hi : i < m) :
    (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := by
  classical
  have hmn := S.hmn
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    obtain ⟨τ, hτG, t, hτT, hτpr, hτfix, hτi⟩ := S.cover i hi y hyG hyfix
    have hgood := good_of_comm S hyG hyc
    have hdig : ∀ j ≤ i, c.E.dg t j = app y j := by
      intro j hj
      rw [c.E.dg_pr hτpr (by omega)]
      rcases Nat.lt_or_ge j i with hlt | hge
      · rw [hτfix j hlt, hyfix j hlt]
      · obtain rfl : j = i := by omega
        exact hτi
    rw [List.mem_toFinset]
    rcases hA i hi t hτT with h | h | h
    · rw [hdig i le_rfl] at h
      exact h
    · have := condK_of_good S hi (hgood.1 i hi).1 (hgood.1 i hi).2 (x := c.E.idC) (t := t)
        (fun j hj => by
          rw [hdig j hj, c.E.dg_pr c.E.idC_pr (app_lt y (by omega)), app_one])
      rw [this] at h
      exact absurd h (by simp)
    · have h1 := sub_sound S (m - 1 - i) (i + 1) (by omega) τ t hτpr hτG
      rw [h] at h1
      have : y ∈ Yc c.E m c.FXs c.lab Gp g g (i + 1) t := by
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

/-- At depth `m` the centraliser stabiliser chain has at most one element. -/
theorem Cset_six {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m} (S : Setup Gp g g c) :
    (Cset Gp g m).card ≤ 1 := by
  classical
  have : Cset Gp g m ⊆ {1} := by
    intro y hy
    rw [mem_Cset] at hy
    rw [Finset.mem_singleton]
    exact S.base y hy.1 hy.2.2
  exact le_trans (Finset.card_le_card this) (by simp)

/-- Product of the first `d` candidate counts starting at level `i`. -/
@[expose] def Nprod (A : ℕ → List ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (A i).length * Nprod A (i + 1) d

/-- Auxiliary induction bounding `|Cset Gp g i|` by the product of the branch lists `A i`. -/
theorem Cset_bound_aux {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0) :
    ∀ d i : ℕ, i + d = m → (Cset Gp g i).card ≤ Nprod A i d := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = m := by omega
    exact Cset_six S
  | succ d ih =>
    intro i hi
    have h1 := Cset_step S A hA (i := i) (by omega)
    have h2 := ih (i + 1) (by omega)
    calc (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := h1
      _ ≤ (A i).length * Nprod A (i + 1) d := Nat.mul_le_mul_left _ h2

/-- The centraliser of `g` in `Gp` has at most `∏ |A i|` elements, given the branch-pruning hypothesis. -/
theorem Cset_bound {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0) :
    (Cset Gp g 0).card ≤ Nprod A 0 m :=
  Cset_bound_aux S A hA m 0 (by omega)

end CFSG.LeanEval.Ore.CertKit
