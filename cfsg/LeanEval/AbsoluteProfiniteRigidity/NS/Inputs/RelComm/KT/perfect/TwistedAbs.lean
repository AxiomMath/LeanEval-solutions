module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QSS
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedOrder
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedSystem
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedTheta

/-! # Abstract form of NS12 Proposition `thm`(1): the derivative map on `(I → S)^L`

`twAct σ a` is the twisted permutation automorphism of `S^I` (conjugation by `g` on the components
of a semisimple group, see `QSS.components_data`).  `twDeriv` is `y ↦ ∏ⱼ [yⱼ, gⱼ]`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]


/-- **Ordered core of NS12 Prop `thm`** (the part after the ordering lemma: bijection `Ψ`,
elimination words, Claims 1–2 via NS07 Prop 8.4).  `r` is an injective rank function (total order)
on `I`, least at `t`, with each `s ≠ t` lowered by some `σⱼ^{±1}`; take `s0 = t`. -/
theorem twisted_structure_ordered (D : ℕ) {S : Type u} [Group S] [Finite S] (I : Type u)
    [Fintype I] [DecidableEq I] (L : ℕ) (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S)
    (r : I → ℕ) (hr : Function.Injective r) (t : I) (hrt : ∀ s, r t ≤ r s)
    (hlow : ∀ s, s ≠ t → ∃ j, r (σ j s) < r s ∨ r ((σ j)⁻¹ s) < r s)
    (hcyc : 2 * Fintype.card I + ∑ j, cycCount (σ j) + 2 * D ≤ L * Fintype.card I) :
    ∃ (A : Type u) (_ : Fintype A)
      (Ψ : (Fin L → I → S) ≃ A × (Fin D → S × S) × ({s : I // s ≠ t} → S)),
      (∀ y (s : {s : I // s ≠ t}), twDeriv σ a y s = (Ψ y).2.2 s) ∧
      ∀ (a' : A) (b : {s : I // s ≠ t} → S), ∃ (α β : Fin D → MulAut S) (R : S)
        (e : (Fin D → S × S) ≃ (Fin D → S × S)), ∀ p,
        twDeriv σ a (Ψ.symm (a', p, b)) t =
          R * prodFin fun i => twistComm (α i) (β i) (e p i).1 (e p i).2 := by
  classical
  obtain ⟨Var, hVar, χ, U, Ψ₀, hχ, h1, h2, hbal, hτ, hcnt⟩ :=
    ordered_system_word D L σ a r hr t hrt hlow hcyc
  obtain ⟨u, w, hinj, hW⟩ := word_twisted_D (P := {s : I // s ≠ t}) L (Fintype.card I) D χ U hbal
    hτ hcnt
  letI : Fintype S := Fintype.ofFinite S
  -- reindexing of the free coordinates
  let g : Fin D ⊕ Fin D → Var := Sum.elim u w
  let Rest := {x : Var // x ∉ Set.range g}
  let e0 : Var ≃ Rest ⊕ (Fin D ⊕ Fin D) :=
    (Equiv.Set.sumCompl (Set.range g)).symm.trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective g hinj).symm))
  have he0l : ∀ x : Rest, e0.symm (Sum.inl x) = x.1 := fun x => by
    simp [e0] <;> rfl
  have he0r : ∀ k, e0.symm (Sum.inr k) = g k := fun k => by
    simp [e0]
  let Φ : (Var → S) ≃ (Rest → S) × (Fin D → S × S) :=
    ((Equiv.arrowCongr e0 (Equiv.refl S)).trans (Equiv.sumArrowEquivProdArrow _ _ S)).trans
      (Equiv.prodCongr (Equiv.refl _)
        ((Equiv.sumArrowEquivProdArrow _ _ S).trans (Equiv.arrowProdEquivProdArrow (Fin D) (fun _ => S) (fun _ => S)).symm))
  have hΦ : ∀ f : Var → S, Φ f = ((fun x => f x.1), fun i => (f (u i), f (w i))) := fun f => by
    ext
    · simp [Φ, he0l]
    · simp [Φ, he0r, g]
    · simp [Φ, he0r, g]
  haveI : Finite Rest := Subtype.finite
  refine ⟨Rest → S, Fintype.ofFinite _,
    Ψ₀.trans ((Equiv.prodCongr Φ (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)), ?_, ?_⟩
  · intro y s
    simp [h1]
  · intro a' b
    obtain ⟨α, β, R, e, he⟩ := hW b (Φ.symm (a', fun _ => (1, 1)))
    refine ⟨α, β, R, e, fun p => ?_⟩
    have hy : Ψ₀ (Ψ₀.symm (Φ.symm (a', p), b)) = (Φ.symm (a', p), b) := Ψ₀.apply_symm_apply _
    have hsy : (Ψ₀.trans ((Equiv.prodCongr Φ (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))).symm
        (a', p, b) = Ψ₀.symm (Φ.symm (a', p), b) := by
      simp
    rw [hsy, h2, hy]
    have hc : ∀ q : Fin D → S × S, Φ (Φ.symm (a', q)) = (a', q) := fun q => Φ.apply_symm_apply _
    have hc1 : ∀ q : Fin D → S × S, ∀ j (hj : j ∉ Set.range g), Φ.symm (a', q) j = a' ⟨j, hj⟩ :=
      fun q j hj => by
        have := congrFun ((congrArg Prod.fst (hΦ (Φ.symm (a', q)))).symm.trans
          (congrArg Prod.fst (hc q))) ⟨j, hj⟩
        simpa using this
    have hc2 : ∀ q : Fin D → S × S, ∀ i,
        Φ.symm (a', q) (u i) = (q i).1 ∧ Φ.symm (a', q) (w i) = (q i).2 := fun q i => by
      have := congrFun (congrArg Prod.snd ((hΦ (Φ.symm (a', q))).symm.trans (hc q))) i
      simpa [Prod.ext_iff] using this
    refine he p _ (fun i => hc2 p i) (fun j hju hjw => ?_)
    have hj : j ∉ Set.range g := by
      rintro ⟨k, rfl⟩
      cases k with
      | inl i => exact hju ⟨i, rfl⟩
      | inr i => exact hjw ⟨i, rfl⟩
    show Φ.symm (a', p) j = _
    rw [hc1 p j hj, hc1 _ j hj]

/-- **Combinatorial core of NS12 Prop `thm`** (Lemma `L2`, bijections `Θ`, `Ψ`, Claims 1–2 via
NS07 Prop 8.4, with the ordering lemma): if `⟨σⱼ⟩` is transitive on `I` and
`(L-2)n - ∑ⱼ cycles(σⱼ) ≥ 2D`, there is a coordinate `s0` and a bijection
`Ψ : (S^I)^L ≃ A × (S×S)^D × S^{I∖{s0}}` whose last component is the restriction of `twDeriv` to
`I ∖ {s0}` and such that, for fixed other coordinates, the `s0`-coordinate of `twDeriv` is
(up to a translation and a bijective change of variables) a product of `D` twisted commutators.
No assumption on `S`. -/
theorem twisted_structure (D : ℕ) {S : Type u} [Group S] [Finite S] (I : Type u) [Fintype I] [DecidableEq I]
    [Nonempty I] (L : ℕ) (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S)
    (htrans : ∀ s t : I, ∃ g ∈ Subgroup.closure (Set.range σ), g s = t)
    (hcyc : 2 * Fintype.card I + ∑ j, cycCount (σ j) + 2 * D ≤ L * Fintype.card I) :
    ∃ (s0 : I) (A : Type u) (_ : Fintype A)
      (Ψ : (Fin L → I → S) ≃ A × (Fin D → S × S) × ({s : I // s ≠ s0} → S)),
      (∀ y (s : {s : I // s ≠ s0}), twDeriv σ a y s = (Ψ y).2.2 s) ∧
      ∀ (a' : A) (b : {s : I // s ≠ s0} → S), ∃ (α β : Fin D → MulAut S) (R : S)
        (e : (Fin D → S × S) ≃ (Fin D → S × S)), ∀ p,
        twDeriv σ a (Ψ.symm (a', p, b)) s0 =
          R * prodFin fun i => twistComm (α i) (β i) (e p i).1 (e p i).2 := by
  obtain ⟨t⟩ := ‹Nonempty I›
  obtain ⟨r, hr, hrt, hlow⟩ := exists_rank_order σ htrans t
  obtain ⟨A, hA, Ψ, h1, h2⟩ := twisted_structure_ordered D I L σ a r hr t hrt hlow hcyc
  exact ⟨t, A, hA, Ψ, h1, h2⟩

/-- Permutations have at most `n - moved/2` cycles. -/
theorem two_mul_cycCount_add_moved_le (σ : Equiv.Perm I) :
    2 * cycCount σ + (Finset.univ.filter fun s => σ s ≠ s).card ≤ 2 * Fintype.card I := by
  classical
  let f : I → MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I :=
    fun x => Quotient.mk (MulAction.orbitRel _ _) x
  have hf : ∀ x, f (σ x) = f x := fun x => by
    apply Quotient.sound
    refine MulAction.orbitRel_apply.2 ?_
    exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
  have hsurj : Function.Surjective f := Quotient.mk_surjective
  have key : ∀ q, 2 + ((Finset.univ.filter fun s => σ s ≠ s).filter (fun x => f x = q)).card ≤
      2 * (Finset.univ.filter fun x => f x = q).card := by
    intro q
    obtain ⟨x0, hx0⟩ := hsurj q
    set T := Finset.univ.filter fun x => f x = q with hT
    have hx0T : x0 ∈ T := by simp [hT, hx0]
    have hsub : ((Finset.univ.filter fun s => σ s ≠ s).filter (fun x => f x = q)) ⊆ T := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.2⟩
    have hle := Finset.card_le_card hsub
    by_cases h1 : T.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have : ((Finset.univ.filter fun s => σ s ≠ s).filter (fun x => f x = q)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h2 : σ x ∈ T := by simp [hT, hf, hx.2]
        have h3 : x ∈ T := by simp [hT, hx.2]
        rw [ha, Finset.mem_singleton] at h2 h3
        exact hx.1 (h2.trans h3.symm)
      rw [this, h1]; simp
    · have : 0 < T.card := Finset.card_pos.mpr ⟨x0, hx0T⟩
      omega
  have h1 : Fintype.card I = ∑ q : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I,
      (Finset.univ.filter fun x => f x = q).card := by
    rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise (by simp)
  have h2 : (Finset.univ.filter fun s => σ s ≠ s).card = ∑ q : MulAction.orbitRel.Quotient
      (Subgroup.zpowers σ) I, ((Finset.univ.filter fun s => σ s ≠ s).filter (fun x => f x = q)).card :=
    Finset.card_eq_sum_card_fiberwise (by simp)
  have : Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I) =
      cycCount σ := (Nat.card_eq_fintype_card).symm
  rw [h1, h2, Finset.mul_sum, ← this]
  have h3 : 2 * Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I) =
      ∑ _q : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I, 2 := by simp [mul_comm]
  rw [h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => key q

open scoped Classical in
/-- **Lemma `subsets` (counting)** (NS12): if `W ⊆ A × P × B` has density `≥ 1 - ε/6`, then at least
`5/6` of the `b ∈ B` admit some `a` such that the slice `{p | (a,p,b) ∈ W}` has density `≥ 1 - ε`. -/
theorem exists_dense_slices {A P B : Type*} [Fintype A] [Fintype P] [Fintype B] [Nonempty A]
    [Nonempty P] {ε : ℝ} (hε : 0 < ε) (W : Finset (A × P × B))
    (hW : (1 - ε / 6) * ((Fintype.card A : ℝ) * Fintype.card P * Fintype.card B) ≤ W.card) :
    (5 / 6 : ℝ) * (Fintype.card B : ℝ) ≤
      ((Finset.univ.filter fun b : B => ∃ a : A,
        (1 - ε) * (Fintype.card P : ℝ) ≤
          ((Finset.univ.filter fun p : P => (a, p, b) ∈ W).card : ℝ)).card : ℝ) := by
  classical
  set nA : ℝ := (Fintype.card A : ℝ) with hnA
  set nP : ℝ := (Fintype.card P : ℝ) with hnP
  set nB : ℝ := (Fintype.card B : ℝ) with hnB
  have hApos : 0 < nA := by rw [hnA]; exact_mod_cast Fintype.card_pos
  have hPpos : 0 < nP := by rw [hnP]; exact_mod_cast Fintype.card_pos
  let f : A → P → B → ℝ := fun a p b => if (a, p, b) ∈ W then 0 else 1
  let sl : A → B → Finset P := fun a b => Finset.univ.filter fun p => (a, p, b) ∈ W
  have hslice : ∀ a b, ∑ p, f a p b = nP - (sl a b).card := by
    intro a b
    have : ∑ p, f a p b = ∑ p, (1 - if (a, p, b) ∈ W then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [f]; split_ifs <;> simp
    rw [this, Finset.sum_sub_distrib, Finset.sum_boole]
    simp [hnP, sl]
  have hg : ∑ a, ∑ p, ∑ b, (if (a, p, b) ∈ W then (1 : ℝ) else 0) = W.card := by
    have h1 : ∑ x : A × P × B, (if x ∈ W then (1 : ℝ) else 0) = W.card := by
      rw [Finset.sum_boole]; simp
    rw [← h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have htot : ∑ b, ∑ a, ∑ p, f a p b = nA * nP * nB - W.card := by
    have : ∀ a p b, f a p b = 1 - if (a, p, b) ∈ W then (1 : ℝ) else 0 := by
      intro a p b; simp only [f]; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun a _ => (Finset.sum_comm :
      ∑ b, ∑ p, (1 - if (a, p, b) ∈ W then (1 : ℝ) else 0) =
        ∑ p, ∑ b, (1 - if (a, p, b) ∈ W then (1 : ℝ) else 0))]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hg]
    simp [hnA, hnP, hnB, mul_assoc]
  set Good := Finset.univ.filter fun b : B => ∃ a : A,
    (1 - ε) * nP ≤ ((Finset.univ.filter fun p : P => (a, p, b) ∈ W).card : ℝ) with hGood
  let u : B → ℝ := fun b => ∑ a, ∑ p, f a p b
  have hu0 : ∀ b, 0 ≤ u b := fun b => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun p _ => by
    simp only [f]; split_ifs <;> norm_num
  have hbad : ∀ b ∉ Good, ε * nA * nP ≤ u b := by
    intro b hb
    have hb' : ∀ a : A, (sl a b).card < (1 - ε) * nP := by
      intro a
      by_contra h
      exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, not_lt.1 h⟩)
    calc ε * nA * nP = ∑ _a : A, ε * nP := by simp [hnA]; ring
      _ ≤ u b := Finset.sum_le_sum fun a _ => by
        rw [hslice]; have := hb' a; linarith
  have hsum : ∑ b, u b ≤ ε / 6 * (nA * nP * nB) := by
    have : ∑ b, u b = nA * nP * nB - W.card := htot
    rw [this]; linarith
  have hbadsum : ((Finset.univ.filter fun b => b ∉ Good).card : ℝ) * (ε * nA * nP) ≤ ∑ b, u b := by
    calc ((Finset.univ.filter fun b => b ∉ Good).card : ℝ) * (ε * nA * nP)
        = ∑ _b ∈ Finset.univ.filter fun b => b ∉ Good, ε * nA * nP := by simp
      _ ≤ ∑ b ∈ Finset.univ.filter fun b => b ∉ Good, u b :=
        Finset.sum_le_sum fun b hb => hbad b (Finset.mem_filter.1 hb).2
      _ ≤ ∑ b, u b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun b _ _ => hu0 b
  have hpart : (Good.card : ℝ) + (Finset.univ.filter fun b => b ∉ Good).card = nB := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B)) (fun b => b ∈ Good)
    have h2 : (Finset.univ.filter fun b => b ∈ Good) = Good := by ext; simp
    rw [h2, Finset.card_univ] at this
    rw [hnB]; exact_mod_cast this
  have hpos : 0 < ε * nA * nP := by positivity
  have hle : (Finset.univ.filter fun b => b ∉ Good).card ≤ nB / 6 := by
    have h1 : ((Finset.univ.filter fun b => b ∉ Good).card : ℝ) * (ε * nA * nP) ≤
        (nB / 6) * (ε * nA * nP) := by nlinarith
    exact le_of_mul_le_mul_right h1 hpos
  linarith

/-- Numerical inequality: `m^(-4/5) ≤ (5/6) λ(m)` for `m ≥ 2`. -/
theorem rpow_neg_four_fifths_le (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 5 / 6 * twistLam m := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := (m : ℝ) ^ (1 / 5 : ℝ) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hx5 : x ^ 5 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  have hp : ∀ k : ℕ, (m : ℝ) ^ (-((k : ℝ) / 5)) = (x ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg hm0, hx, ← Real.rpow_natCast, ← Real.rpow_mul hm0]
    congr 2; ring
  have h4 : (m : ℝ) ^ (-(4 / 5 : ℝ)) = (x ^ 4)⁻¹ := by simpa using hp 4
  have h3 : (m : ℝ) ^ (-(3 / 5 : ℝ)) = (x ^ 3)⁻¹ := by simpa using hp 3
  unfold twistLam
  split_ifs with h
  · rw [h4, h3]
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h
    have : (6 / 5 : ℝ) ≤ x := by
      by_contra hlt
      push Not at hlt
      have : x ^ 5 < (6 / 5) ^ 5 := pow_lt_pow_left₀ hlt hxpos.le (by norm_num)
      norm_num at this; linarith
    have hx3 : 0 < x ^ 3 := by positivity
    rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hx3]
    nlinarith [pow_pos hxpos 3]
  · have hm' : m = 2 := by omega
    rw [h4]
    have hx5' : x ^ 5 = 2 := by rw [hx5, hm']; norm_num
    have : (6 / 5 : ℝ) ≤ x ^ 4 := by
      by_contra hlt
      push Not at hlt
      have hx4 : 0 < x ^ 4 := by positivity
      have : x ^ 5 = x * x ^ 4 := by ring
      have hx1 : (5 / 3 : ℝ) < x := by nlinarith
      have : (5 / 3 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hx1 (by norm_num) (by norm_num)
      norm_num at this; linarith
    rw [mul_one, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- **Abstract NS12 Proposition `thm`(1)** (from `twisted_structure`, `two_mul_cycCount_add_moved_le`,
Theorem `T1` and Lemma `subsets`).  `δ₀ = ε/6`; `m` is the quasirandomness degree of `S` given by
`T1`.  The hypotheses: `⟨σⱼ⟩` transitive on `I`, at least `Dc q/p` of the `σⱼ` move `≥ p/q` of
`I`. -/
theorem twisted_dense_abs (hT1 : KeyThm.TwistedQuasisimple.{u}) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Dc : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧
      ∀ (I : Type u) [Fintype I] [DecidableEq I], 3 ≤ Fintype.card I →
      ∀ (L : ℕ) (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S),
      (∀ s t : I, ∃ g ∈ Subgroup.closure (Set.range σ), g s = t) →
      ∀ (J : Finset (Fin L)) (p q : ℕ), 0 < p → 0 < q →
        (∀ j ∈ J, p * Fintype.card I ≤ q * (Finset.univ.filter fun s => σ j s ≠ s).card) →
        Dc * q ≤ p * J.card →
        ∀ W : Set (Fin L → I → S), (1 - δ₀) * (Nat.card (Fin L → I → S) : ℝ) ≤ Nat.card W →
          (m : ℝ) ^ (-(4 / 5 : ℝ)) * Nat.card (I → S) ≤
            Nat.card ((twDeriv σ a) '' W) := by
  classical
  obtain ⟨ε, hε, D, H⟩ := hT1
  refine ⟨ε / 6, by positivity, 4 + 2 * D, ?_⟩
  intro S _ _ hS
  obtain ⟨m, hm2, hmq, Hm⟩ := H S hS
  refine ⟨m, hm2, hmq, ?_⟩
  intro I _ _ h3 L σ a htrans J p q hp hq hmv hJ W hW
  haveI : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  set n := Fintype.card I with hn
  -- the cycle count hypothesis
  have hcyc : 2 * n + ∑ j, cycCount (σ j) + 2 * D ≤ L * n := by
    have hc : ∀ j, 2 * cycCount (σ j) + (Finset.univ.filter fun s => σ j s ≠ s).card ≤ 2 * n :=
      fun j => two_mul_cycCount_add_moved_le (σ j)
    have h1 : 2 * ∑ j, cycCount (σ j) + ∑ j, (Finset.univ.filter fun s => σ j s ≠ s).card ≤
        L * (2 * n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _j : Fin L, 2 * n := Finset.sum_le_sum fun j _ => hc j
        _ = _ := by simp
    have h2 : ∑ j ∈ J, (Finset.univ.filter fun s => σ j s ≠ s).card ≤
        ∑ j, (Finset.univ.filter fun s => σ j s ≠ s).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3' : J.card * (p * n) ≤ q * ∑ j ∈ J, (Finset.univ.filter fun s => σ j s ≠ s).card := by
      rw [Finset.mul_sum]
      calc J.card * (p * n) = ∑ _j ∈ J, p * n := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => hmv j hj
    have h4 : (4 + 2 * D) * n ≤ ∑ j ∈ J, (Finset.univ.filter fun s => σ j s ≠ s).card := by
      have : q * ((4 + 2 * D) * n) ≤ q * ∑ j ∈ J, (Finset.univ.filter fun s => σ j s ≠ s).card :=
        calc q * ((4 + 2 * D) * n) = ((4 + 2 * D) * q) * n := by ring
          _ ≤ (p * J.card) * n := Nat.mul_le_mul_right _ hJ
          _ = J.card * (p * n) := by ring
          _ ≤ _ := h3'
      exact Nat.le_of_mul_le_mul_left this hq
    have h5 : D * 2 ≤ D * n := Nat.mul_le_mul_left D (by omega)
    nlinarith
  obtain ⟨s0, A, _, Ψ, htail, hcomm⟩ := twisted_structure D I L σ a htrans hcyc
  letI : Fintype S := Fintype.ofFinite S
  set N := Nat.card S with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Nat.card_pos
  let W' : Finset (A × (Fin D → S × S) × ({s : I // s ≠ s0} → S)) :=
    Finset.univ.filter fun x => Ψ.symm x ∈ W
  have hWc : Nat.card W = W'.card := by
    rw [← Nat.card_congr (Equiv.subtypeEquiv Ψ.symm (fun x => Iff.rfl) :
      {x // Ψ.symm x ∈ W} ≃ ↥W), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hTc : Nat.card (Fin L → I → S) = Fintype.card (A × (Fin D → S × S) × ({s : I // s ≠ s0} → S)) := by
    rw [Nat.card_congr Ψ, Nat.card_eq_fintype_card]
  haveI : Nonempty A := ⟨(Ψ (fun _ _ => 1)).1⟩
  have hW2 : (1 - ε / 6) * ((Fintype.card A : ℝ) * Fintype.card (Fin D → S × S) *
      Fintype.card ({s : I // s ≠ s0} → S)) ≤ W'.card := by
    have h1 : ((Fintype.card A : ℝ) * Fintype.card (Fin D → S × S) *
        Fintype.card ({s : I // s ≠ s0} → S)) = (Nat.card (Fin L → I → S) : ℝ) := by
      rw [hTc]; simp [Fintype.card_prod, mul_assoc]
    rw [h1, ← hWc]; exact hW
  have hG := exists_dense_slices hε W' hW2
  set G := Finset.univ.filter fun b : {s : I // s ≠ s0} → S => ∃ a' : A,
    (1 - ε) * (Fintype.card (Fin D → S × S) : ℝ) ≤
      ((Finset.univ.filter fun p : Fin D → S × S => (a', p, b) ∈ W').card : ℝ) with hGdef
  let ι : ({s : I // s ≠ s0} → S) → S → I → S := fun b r s => if h : s = s0 then r else b ⟨s, h⟩
  have key : ∀ b : {b // b ∈ G}, ∃ Y : Set S, twistLam m * N ≤ (Nat.card Y : ℝ) ∧
      ∀ r ∈ Y, ι b.1 r ∈ twDeriv σ a '' W := by
    rintro ⟨b, hb⟩
    obtain ⟨a', ha'⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨α, β, R, e, he⟩ := hcomm a' b
    let X : Set (Fin D → S × S) := {p | (a', p, b) ∈ W'}
    have hXc : Nat.card X = (Finset.univ.filter fun p : Fin D → S × S => (a', p, b) ∈ W').card := by
      have hXe : X = ↑(Finset.univ.filter fun p : Fin D → S × S => (a', p, b) ∈ W') := by
        ext p; simp [X]
      rw [hXe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hXd : (1 - ε) * (Nat.card (Fin D → S × S) : ℝ) ≤ Nat.card (e '' X) := by
      rw [Nat.card_image_of_injective e.injective, hXc, Nat.card_eq_fintype_card]
      exact ha'
    have hT := Hm α β (e '' X) hXd
    refine ⟨(fun t => R * t) '' ((fun p : Fin D → S × S => prodFin fun i =>
      twistComm (α i) (β i) (p i).1 (p i).2) '' (e '' X)), ?_, ?_⟩
    · rwa [Nat.card_image_of_injective (mul_right_injective R)]
    · rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      have hp' : (a', p, b) ∈ W' := hp
      have hyW : Ψ.symm (a', p, b) ∈ W := (Finset.mem_filter.1 hp').2
      refine ⟨_, hyW, ?_⟩
      funext s
      by_cases hs : s = s0
      · subst hs; simp only [ι, dif_pos rfl]; exact he p
      · simp only [ι, dif_neg hs]
        rw [htail _ ⟨s, hs⟩, Equiv.apply_symm_apply]
  choose Y hY1 hY2 using key
  let f : (Σ b : {b // b ∈ G}, Y b) → ↥(twDeriv σ a '' W) :=
    fun x => ⟨ι x.1.1 x.2.1, hY2 x.1 x.2.1 x.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨b, hb⟩, ⟨r, hr⟩⟩ ⟨⟨b', hb'⟩, ⟨r', hr'⟩⟩ h
    have h' : ι b r = ι b' r' := congrArg Subtype.val h
    have h1 : r = r' := by simpa [ι] using congrFun h' s0
    have h2 : b = b' := by
      funext t
      simpa [ι, t.2] using congrFun h' t.1
    subst h1; subst h2; rfl
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hcard
  have hsum : (G.card : ℝ) * (twistLam m * N) ≤ Nat.card ((twDeriv σ a) '' W) := by
    have : (G.card : ℝ) * (twistLam m * N) ≤ ∑ b : {b // b ∈ G}, (Nat.card (Y b) : ℝ) := by
      calc (G.card : ℝ) * (twistLam m * N) = ∑ _b : {b // b ∈ G}, twistLam m * N := by simp
        _ ≤ _ := Finset.sum_le_sum fun b _ => hY1 b
    refine this.trans ?_
    exact_mod_cast hcard
  have hlam : 0 ≤ twistLam m := by
    unfold twistLam; split_ifs
    · positivity
    · norm_num
  have hB : (Fintype.card ({s : I // s ≠ s0} → S) : ℝ) = (N : ℝ) ^ (n - 1) := by
    have hc : Fintype.card {s : I // s ≠ s0} = n - 1 := by
      have h := Fintype.card_subtype_compl (fun s : I => s = s0)
      exact h.trans (by rw [Fintype.card_subtype_eq])
    rw [Fintype.card_fun, hc]
    simp [hN, Nat.card_eq_fintype_card]
  have hI : (Nat.card (I → S) : ℝ) = (N : ℝ) ^ n := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I)]; push_cast; rfl
  have hn1 : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * N := by
    rw [← pow_succ]; congr 1; omega
  rw [hI]
  calc (m : ℝ) ^ (-(4 / 5 : ℝ)) * (N : ℝ) ^ n ≤ (5 / 6 * twistLam m) * (N : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (rpow_neg_four_fifths_le m hm2) (by positivity)
    _ = twistLam m * N * (5 / 6 * (N : ℝ) ^ (n - 1)) := by rw [hn1]; ring
    _ ≤ twistLam m * N * G.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hB]; convert hG
    _ = (G.card : ℝ) * (twistLam m * N) := by ring
    _ ≤ _ := hsum

open KeyThm in
/-- `QSS.components_data`, with the index set identified with the set of components and the
permutations with the conjugation action on it. -/
theorem components_data_ident {G : Type u} [Group G] [Finite G] (N Z : Subgroup G) [N.Normal]
    [Z.Normal] (hZN : Z < N) (hZc : Z ≤ Subgroup.center G) (hperf : ⁅N, N⁆ = N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (I : Type u) (_ : Fintype I) (_ : DecidableEq I)
      (π : (I → S) →* G) (e : I ≃ {M : Subgroup G // QSS.Comp.IsMinS N Z M}),
      IsQuasisimple S ∧ (∀ x, π x ∈ N) ∧ (∀ n ∈ N, ∃ x, π x = n) ∧
      ∀ g : G, ∃ (σ : Equiv.Perm I) (a : I → MulAut S),
        (∀ s, (e (σ s) : Subgroup G) = QSS.Comp.cj g (e s)) ∧
        ∀ x : I → S, g⁻¹ * π x * g = π (fun s => a s (x (σ s))) := by
  classical
  obtain ⟨M₀, h₀⟩ := QSS.Comp.exists_minS hZN
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let I := {M : Subgroup G // QSS.Comp.IsMinS N Z M}
  letI : Fintype I := Fintype.ofFinite I
  have hex : ∀ M : I, ∃ g, QSS.Comp.cj g M₀ = M := fun M => h₀.exists_cj hZN hZc hperf hmin M.2
  choose gM hgM using hex
  have hQ : ∀ M : I, QSS.Comp.cj (gM M) ⁅M₀, M₀⁆ = ⁅(M : Subgroup G), (M : Subgroup G)⁆ := fun M => by
    rw [QSS.Comp.cj_commutator, hgM M]
  let φ : ∀ _ : I, ↥⁅M₀, M₀⁆ →* G := fun M => (MulAut.conj (gM M)).toMonoidHom.comp
    ⁅M₀, M₀⁆.subtype
  have hφ : ∀ (M : I) x, φ M x = gM M * x * (gM M)⁻¹ := fun M x => by simp [φ, MulAut.conj_apply]
  have hφmem : ∀ (M : I) x, φ M x ∈ ⁅(M : Subgroup G), (M : Subgroup G)⁆ := fun M x => by
    rw [← hQ, QSS.Comp.mem_cj, hφ]; simp [mul_assoc]
  have hcomm : Pairwise fun i j : I => ∀ x y, Commute (φ i x) (φ j y) := by
    intro i j hij x y
    exact i.2.commute_comm j.2 (fun h => hij (Subtype.ext h)) hZc (hφmem i x)
      ((Subgroup.commutator_le_self _) (hφmem j y))
  let π := MonoidHom.noncommPiCoprod φ hcomm
  have hπ1 : ∀ M s, π (Pi.mulSingle M s) = φ M s := fun M s =>
    MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have hrange : π.range = ⨆ M : I, (φ M).range := MonoidHom.noncommPiCoprod_range φ
  have hπN : π.range ≤ N := by
    rw [hrange]
    exact iSup_le fun M => by
      rintro _ ⟨x, rfl⟩
      exact M.2.2.1 ((Subgroup.commutator_le_self _) (hφmem M x))
  have hNπ : N ≤ π.range := by
    have h1 : N ≤ π.range ⊔ Z := by
      rw [← QSS.Comp.iSup_minS hZN hZc hperf hmin]
      refine iSup_le fun M => ?_
      rw [← M.2.sup_eq hZN hZc hperf hmin]
      refine sup_le_sup_right ?_ Z
      intro x hx
      rw [hrange]
      rw [← hQ M, QSS.Comp.mem_cj] at hx
      refine Subgroup.mem_iSup_of_mem M ⟨⟨(gM M)⁻¹ * x * gM M, hx⟩, ?_⟩
      rw [hφ]; simp [mul_assoc]
    calc N = ⁅N, N⁆ := hperf.symm
      _ ≤ ⁅π.range ⊔ Z, π.range ⊔ Z⁆ := Subgroup.commutator_mono h1 h1
      _ ≤ ⁅π.range, π.range⁆ := QSS.Comp.commutator_sup_le hZc _ _
      _ ≤ π.range := Subgroup.commutator_le_self _
  refine ⟨↥⁅M₀, M₀⁆, inferInstance, inferInstance, I, inferInstance, inferInstance, π,
    Equiv.refl _, h₀.isQuasisimple hZN hZc hperf hmin, fun x => hπN ⟨x, rfl⟩, fun n hn => hNπ hn, ?_⟩
  intro g
  let σ : Equiv.Perm I :=
    { toFun := fun M => ⟨QSS.Comp.cj g M, M.2.conj g⟩
      invFun := fun M => ⟨QSS.Comp.cj g⁻¹ M, M.2.conj g⁻¹⟩
      left_inv := fun M => Subtype.ext (QSS.Comp.cj_inv_cj g M)
      right_inv := fun M => Subtype.ext (QSS.Comp.cj_cj_inv g M) }
  have hσ : ∀ M : I, (σ M : Subgroup G) = QSS.Comp.cj g M := fun M => rfl
  have hnorm : ∀ M : I, QSS.Comp.cj ((gM M)⁻¹ * g⁻¹ * gM (σ M)) ⁅M₀, M₀⁆ = ⁅M₀, M₀⁆ := fun M => by
    have : QSS.Comp.cj ((gM M)⁻¹ * g⁻¹ * gM (σ M)) M₀ = M₀ := by
      rw [← QSS.Comp.cj_cj, ← QSS.Comp.cj_cj, hgM (σ M), hσ, QSS.Comp.cj_inv_cj, ← hgM M, QSS.Comp.cj_inv_cj]
    rw [QSS.Comp.cj_commutator, this]
  let a : I → MulAut ↥⁅M₀, M₀⁆ := fun M => QSS.Comp.conjAut _ _ (hnorm M)
  refine ⟨σ, a, fun s => rfl, fun x => ?_⟩
  let T : (I → ↥⁅M₀, M₀⁆) →* (I → ↥⁅M₀, M₀⁆) :=
    { toFun := fun x s => a s (x (σ s))
      map_one' := by funext s; simp
      map_mul' := by intro x y; funext s; simp }
  have key : (MulAut.conj g⁻¹).toMonoidHom.comp π = π.comp T := by
    refine MonoidHom.pi_ext fun M s => ?_
    have hT : T (Pi.mulSingle M s) = Pi.mulSingle (σ.symm M) (a (σ.symm M) s) := by
      funext M'
      simp only [T, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_apply]
      by_cases hM' : M' = σ.symm M
      · subst hM'; simp
      · have : σ M' ≠ M := fun h => hM' (by rw [← h, Equiv.symm_apply_apply])
        simp [hM', this]
    have hval : ∀ M'' : I, φ M'' (a M'' s) = g⁻¹ * φ (σ M'') s * g := fun M'' => by
      rw [hφ, hφ, QSS.Comp.conjAut_apply]
      group
    simp only [MonoidHom.coe_comp, Function.comp_apply, hT, hπ1]
    rw [hval, Equiv.apply_symm_apply]
    simp [MulAut.conj_apply]
  have := DFunLike.congr_fun key x
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv] at this
  exact this

end NikolovSegal.RelComm
