module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWordStep

/-! # Colour types of words and extraction of `D` twisted commutators (NS07 Prop 8.4, NS12 Claim 2)

A *colouring* `χ : Var → Option ℕ` of the variables of a word; uncoloured variables and all
parameters are ignored by the colour type.  `colType χ w` is the sequence `τ(w)` of NS07 §8:
the colours of the letters of `w` read left to right, where in every maximal run of consecutive
coloured letters that are inverses of variables of the same colour only one letter is kept. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

open KeyThm KeyThm.QSS
open scoped Classical


theorem twistComm_conj {S : Type*} [Group S] (g : S) (α β : MulAut S) (x y : S) :
    g * twistComm α β x y * g⁻¹ =
      twistComm (MulAut.conj g * α * (MulAut.conj g)⁻¹) (MulAut.conj g * β * (MulAut.conj g)⁻¹)
        (g * x * g⁻¹) (g * y * g⁻¹) := by
  simp only [twistComm, MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply,
    MulAut.conj_symm_apply]
  group

theorem prodFin_conj {S : Type*} [Group S] (g : S) {n : ℕ} (x : Fin n → S) :
    prodFin (fun i => g * x i * g⁻¹) = g * prodFin x * g⁻¹ := by
  have := map_list_prod (MulAut.conj g) (List.ofFn x)
  simp only [MulAut.conj_apply] at this
  unfold prodFin
  rw [this, List.map_ofFn]
  rfl

theorem prodFin_succ {S : Type*} [Group S] {n : ℕ} (f : Fin (n + 1) → S) :
    prodFin f = f 0 * prodFin (fun i : Fin n => f i.succ) := by
  unfold prodFin
  rw [List.ofFn_succ, List.prod_cons]

theorem inj_cons {Var : Type*} {d : ℕ} (u0 v0 : Var) (u1 w1 : Fin d → Var)
    (hinj1 : Function.Injective (Sum.elim u1 w1)) (hne : u0 ≠ v0)
    (h : ∀ i, u1 i ≠ u0 ∧ u1 i ≠ v0 ∧ w1 i ≠ u0 ∧ w1 i ≠ v0) :
    Function.Injective (Sum.elim (Fin.cons u0 u1 : Fin (d + 1) → Var)
      (Fin.cons v0 w1 : Fin (d + 1) → Var)) := by
  rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij <;>
    induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at hij <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      Fin.succ_inj, reduceCtorEq, and_false, or_false, false_and] <;>
    first
    | rfl
    | exact absurd hij hne
    | exact absurd hij.symm hne
    | exact absurd hij (h _).1
    | exact absurd hij.symm (h _).1
    | exact absurd hij (h _).2.1
    | exact absurd hij.symm (h _).2.1
    | exact absurd hij (h _).2.2.1
    | exact absurd hij.symm (h _).2.2.1
    | exact absurd hij (h _).2.2.2
    | exact absurd hij.symm (h _).2.2.2
    | exact Sum.inl.inj (hinj1 (a₁ := Sum.inl _) (a₂ := Sum.inl _) hij)
    | exact Sum.inr.inj (hinj1 (a₁ := Sum.inr _) (a₂ := Sum.inr _) hij)
    | exact absurd (hinj1 (a₁ := Sum.inl _) (a₂ := Sum.inr _) hij) (by simp)
    | exact absurd (hinj1 (a₁ := Sum.inr _) (a₂ := Sum.inl _) hij) (by simp)


/-- The bijection `(x,y) ↦ (ξ,η)` of one extraction step. -/
def e0Equiv {S : Type*} [Group S] (φ θ : MulAut S) (z1 z2 : S ≃ S) (A B C Dm : S) :
    S × S ≃ S × S :=
  Equiv.prodCongr (z1.trans (invMulEquiv (tU2 φ θ A C Dm) A⁻¹))
    (z2.trans (invMulEquiv (tU1 φ θ A Dm) (B⁻¹ * (tU2 φ θ A C Dm)⁻¹)))

theorem e0Equiv_fst {S : Type*} [Group S] (φ θ : MulAut S) (z1 z2 : S ≃ S) (A B C Dm : S)
    (p : S × S) : (e0Equiv φ θ z1 z2 A B C Dm p).1 = tXi φ θ A C Dm (z1 p.1) := rfl

theorem e0Equiv_snd {S : Type*} [Group S] (φ θ : MulAut S) (z1 z2 : S ≃ S) (A B C Dm : S)
    (p : S × S) : (e0Equiv φ θ z1 z2 A B C Dm p).2 = tEta φ θ A B C Dm (z2 p.2) := by
  simp [e0Equiv, tEta, mul_assoc]

/-- Iterated extraction of twisted commutators, with the remainder `R` on the right. -/
theorem twisted_D_aux {S : Type u} [Group S] {Var P : Type u} [Finite Var] (χ : Var → Option ℕ)
    (n : ℕ) : ∀ (D : ℕ) (U : Word (Var ⊕ P) (MulAut S)), Word.Balanced U →
    Kc (colLetters χ U) ≤ n →
    n + 2 * D ≤ {j : Var | (χ j).isSome ∧ Word.Occ U j}.ncard →
    ∃ (u w : Fin D → Var), Function.Injective (Sum.elim u w) ∧
      (∀ i, (χ (u i)).isSome ∧ Word.Occ U (u i)) ∧ (∀ i, (χ (w i)).isSome ∧ Word.Occ U (w i)) ∧
      ∀ (κ : P → S) (f : Var → S), ∃ (α β : Fin D → MulAut S) (R : S)
        (e : (Fin D → S × S) ≃ (Fin D → S × S)),
        ∀ (p : Fin D → S × S) (f' : Var → S),
          (∀ i, f' (u i) = (p i).1 ∧ f' (w i) = (p i).2) →
          (∀ j, j ∉ Set.range u → j ∉ Set.range w → f' j = f j) →
          Word.ev (Sum.elim f' κ) U =
            prodFin (fun i => twistComm (α i) (β i) (e p i).1 (e p i).2) * R := by
  intro D
  induction D with
  | zero =>
    intro U _ _ _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun a _ _ => by rcases a with i | i <;> exact i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    · intro κ f
      refine ⟨fun i => i.elim0, fun i => i.elim0, Word.ev (Sum.elim f κ) U, Equiv.refl _, ?_⟩
      intro p f' _ hf
      have : f' = f := by
        funext j
        exact hf j (by simp [Set.range_eq_empty]) (by simp [Set.range_eq_empty])
      subst this
      simp [prodFin]
  | succ d ih =>
    intro U hb hK hc
    have hlt : Kc (colLetters χ U) < {j : Var | (χ j).isSome ∧ Word.Occ U j}.ncard := by omega
    obtain ⟨u0, v0, A, B, C, Dm, E, l1, l2, l3, l4, hU, huv, hu, hv, h1, h2, h3, h4⟩ :=
      exists_crossing_decomp χ U hb hlt
    obtain ⟨hseg, h13, h24⟩ := decomp_facts huv hb hU h1 h2 h3 h4
    obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.1 hu
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.1 hv
    set φ : MulAut S := l3.tw * l1.tw⁻¹ with hφ
    set θ : MulAut S := l4.tw * l2.tw⁻¹ with hθ
    set U1 := restW φ θ A B C Dm E with hU1
    have hb1 : Word.Balanced U1 := restW_balanced φ θ hb hU h1 h2 h3 h4 hseg
    have hK1 : Kc (colLetters χ U1) ≤ n := (restW_Kc χ φ θ hU h1 h2 h3 h4 cu cv hcu hcv).trans hK
    have hocc := restW_occ φ θ hU h1 h2 h3 h4 hseg
    have hOu0 : Word.Occ U u0 := ⟨l1, by simp [hU], h1⟩
    have hOv0 : Word.Occ U v0 := ⟨l2, by simp [hU], h2⟩
    have hset : {j : Var | (χ j).isSome ∧ Word.Occ U j} =
        insert u0 (insert v0 {j : Var | (χ j).isSome ∧ Word.Occ U1 j}) := by
      ext j
      constructor
      · rintro ⟨hj, hO⟩
        by_cases h0 : j = u0
        · exact Or.inl h0
        by_cases h0' : j = v0
        · exact Or.inr (Or.inl h0')
        exact Or.inr (Or.inr ⟨hj, (hocc j).2 ⟨hO, h0, h0'⟩⟩)
      · rintro (rfl | rfl | ⟨hj, hO⟩)
        · exact ⟨hu, hOu0⟩
        · exact ⟨hv, hOv0⟩
        · exact ⟨hj, ((hocc j).1 hO).1⟩
    have hcard : {j : Var | (χ j).isSome ∧ Word.Occ U1 j}.ncard + 2 =
        {j : Var | (χ j).isSome ∧ Word.Occ U j}.ncard := by
      have n1 : v0 ∉ {j : Var | (χ j).isSome ∧ Word.Occ U1 j} := by
        rintro ⟨_, hO⟩
        exact ((hocc v0).1 hO).2.2 rfl
      have n2 : u0 ∉ insert v0 {j : Var | (χ j).isSome ∧ Word.Occ U1 j} := by
        rintro (h | ⟨_, hO⟩)
        · exact huv h
        · exact ((hocc u0).1 hO).2.1 rfl
      rw [hset, Set.ncard_insert_of_notMem n2 (Set.toFinite _),
        Set.ncard_insert_of_notMem n1 (Set.toFinite _)]
    obtain ⟨u1, w1, hinj1, hu1, hw1, hIH⟩ := ih U1 hb1 hK1 (by omega)
    have hrange : ∀ i, u1 i ≠ u0 ∧ u1 i ≠ v0 ∧ w1 i ≠ u0 ∧ w1 i ≠ v0 := by
      intro i
      have a := (hocc _).1 (hu1 i).2
      have b := (hocc _).1 (hw1 i).2
      exact ⟨a.2.1, a.2.2, b.2.1, b.2.2⟩
    refine ⟨Fin.cons u0 u1, Fin.cons v0 w1, inj_cons u0 v0 u1 w1 hinj1 huv hrange, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨hu, hOu0⟩
      | succ i =>
        have a := (hocc _).1 (hu1 i).2
        exact ⟨(hu1 i).1, a.1⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨hv, hOv0⟩
      | succ i =>
        have a := (hocc _).1 (hw1 i).2
        exact ⟨(hw1 i).1, a.1⟩
    intro κ f
    obtain ⟨α1, β1, R1, e1, hIH'⟩ := hIH κ f
    let g : (Fin d → S × S) → Var → S := fun q =>
      Function.extend (Sum.elim u1 w1) (Sum.elim (fun i => (q i).1) (fun i => (q i).2)) f
    have hg1 : ∀ q i, g q (u1 i) = (q i).1 := fun q i => by
      have := hinj1.extend_apply (Sum.elim (fun i => (q i).1) (fun i => (q i).2)) f (Sum.inl i)
      simpa using this
    have hg2 : ∀ q i, g q (w1 i) = (q i).2 := fun q i => by
      have := hinj1.extend_apply (Sum.elim (fun i => (q i).1) (fun i => (q i).2)) f (Sum.inr i)
      simpa using this
    have hg3 : ∀ q j, j ∉ Set.range u1 → j ∉ Set.range w1 → g q j = f j := by
      intro q j hj1 hj2
      apply Function.extend_apply'
      rintro ⟨a | a, ha⟩
      · exact hj1 ⟨a, by simpa using ha⟩
      · exact hj2 ⟨a, by simpa using ha⟩
    let e0 : (Fin d → S × S) → (S × S ≃ S × S) := fun q =>
      e0Equiv φ θ (zeta l1.neg l1.tw) (zeta l2.neg l2.tw) (Word.ev (Sum.elim (g q) κ) A)
        (Word.ev (Sum.elim (g q) κ) B) (Word.ev (Sum.elim (g q) κ) C)
        (Word.ev (Sum.elim (g q) κ) Dm)
    let X : (S × S) × (Fin d → S × S) ≃ (S × S) × (Fin d → S × S) :=
      (Equiv.prodComm _ _).trans ((Equiv.prodShear e1 e0).trans (Equiv.prodComm _ _))
    let e : (Fin (d + 1) → S × S) ≃ (Fin (d + 1) → S × S) :=
      (Fin.consEquiv (fun _ : Fin (d + 1) => S × S)).symm.trans (X.trans (Fin.consEquiv (fun _ : Fin (d + 1) => S × S)))
    have he0 : ∀ p, e p 0 = e0 (fun i => p i.succ) (p 0) := fun p => rfl
    have hes : ∀ p i, e p i.succ = e1 (fun i => p i.succ) i := fun p i => rfl
    refine ⟨Fin.cons φ α1, Fin.cons θ β1, R1, e, ?_⟩
    intro p f' hp hf
    set q : Fin d → S × S := fun i => p i.succ with hq
    have hp0 : f' u0 = (p 0).1 ∧ f' v0 = (p 0).2 := by simpa using hp 0
    have hagree : ∀ j, j ≠ u0 → j ≠ v0 → f' j = g q j := by
      intro j hj0 hj0'
      by_cases hj1 : ∃ i, u1 i = j
      · obtain ⟨i, rfl⟩ := hj1
        rw [hg1]; simpa using (hp i.succ).1
      by_cases hj2 : ∃ i, w1 i = j
      · obtain ⟨i, rfl⟩ := hj2
        rw [hg2]; simpa using (hp i.succ).2
      push Not at hj1 hj2
      rw [hg3 q j (by rintro ⟨i, hi⟩; exact hj1 i hi) (by rintro ⟨i, hi⟩; exact hj2 i hi)]
      apply hf
      · rintro ⟨i, hi⟩
        induction i using Fin.cases with
        | zero => exact hj0 (by simpa using hi.symm)
        | succ i => exact hj1 i (by simpa using hi)
      · rintro ⟨i, hi⟩
        induction i using Fin.cases with
        | zero => exact hj0' (by simpa using hi.symm)
        | succ i => exact hj2 i (by simpa using hi)
    have cong : ∀ Y : Word (Var ⊕ P) (MulAut S),
        (∀ l ∈ Y, l.nm ≠ Sum.inl u0 ∧ l.nm ≠ Sum.inl v0) →
        Word.ev (Sum.elim f' κ) Y = Word.ev (Sum.elim (g q) κ) Y := by
      intro Y hY
      apply Word.ev_congr_ex
      intro l hl
      rcases hn : l.nm with j | s
      · have := hY l hl
        rw [hn] at this
        simp only [Sum.elim_inl]
        exact hagree j (fun h => this.1 (by rw [h])) (fun h => this.2 (by rw [h]))
      · simp
    have hU1ev : Word.ev (Sum.elim f' κ) U1 = prodFin (fun i => twistComm (α1 i) (β1 i)
        (e1 q i).1 (e1 q i).2) * R1 := by
      rw [Word.ev_congr_ex (Sum.elim f' κ) (Sum.elim (g q) κ) U1 ?_]
      · exact hIH' q (g q) (fun i => ⟨hg1 q i, hg2 q i⟩) (fun j h1 h2 => hg3 q j h1 h2)
      · intro l hl
        rcases hn : l.nm with j | s
        · have := (hocc j).1 ⟨l, hl, hn⟩
          simp only [Sum.elim_inl]
          exact hagree j this.2.1 this.2.2
        · simp
    have eA := cong A (fun l hl => hseg l (by simp [hl]))
    have eB := cong B (fun l hl => hseg l (by simp [hl]))
    have eC := cong C (fun l hl => hseg l (by simp [hl]))
    have eD := cong Dm (fun l hl => hseg l (by simp [hl]))
    rw [hU, ev_decomp (Sum.elim f' κ) A B C Dm E l1 l2 l3 l4 (h3.trans h1.symm) (h4.trans h2.symm)
      h13 h24, ← hφ, ← hθ, ← hU1, hU1ev, eA, eB, eC, eD, letter_ev_inl f' κ l1 u0 h1,
      letter_ev_inl f' κ l2 v0 h2, hp0.1, hp0.2, prodFin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, he0, hes, mul_assoc]
    rw [e0Equiv_fst, e0Equiv_snd]

/-- **NS07 Proposition 8.4 (iterated) with the group-side extraction** (NS12 Claim 2): a balanced
word whose colour type is a subsequence of `L_n` and with at least `n + 2D` coloured variables
contains `2D` distinct variables `u_i, v_i` such that, whatever the values of the other variables
and of the parameters, the value of the word is `R · ∏ᵢ T_{αᵢ,βᵢ}(ξᵢ, ηᵢ)` where `(ξ, η)` is a
bijective reparametrisation of the values of `(u_i, v_i)`. -/
theorem word_twisted_D {S : Type u} [Group S] {Var P : Type u} [Finite Var] (m n D : ℕ)
    (χ : Var → Option ℕ) (U : Word (Var ⊕ P) (MulAut S)) (hbal : U.Balanced)
    (hτ : (colType χ U).Sublist (seqL m n))
    (hcount : n + 2 * D ≤ Nat.card {j : Var // (χ j).isSome ∧ U.Occ j}) :
    ∃ (u w : Fin D → Var), Function.Injective (Sum.elim u w) ∧
      ∀ (κ : P → S) (f : Var → S), ∃ (α β : Fin D → MulAut S) (R : S)
        (e : (Fin D → S × S) ≃ (Fin D → S × S)),
        ∀ (p : Fin D → S × S) (f' : Var → S),
          (∀ i, f' (u i) = (p i).1 ∧ f' (w i) = (p i).2) →
          (∀ j, j ∉ Set.range u → j ∉ Set.range w → f' j = f j) →
          Word.ev (Sum.elim f' κ) U =
            R * prodFin fun i => twistComm (α i) (β i) (e p i).1 (e p i).2 := by
  have hK : Kc (colLetters χ U) ≤ n := Kc_le_of_colType m hτ
  have hc : n + 2 * D ≤ {j : Var | (χ j).isSome ∧ Word.Occ U j}.ncard := by
    have := Nat.card_coe_set_eq {j : Var | (χ j).isSome ∧ Word.Occ U j}
    exact hcount.trans (le_of_eq this)
  obtain ⟨u, w, hinj, _, _, h⟩ := twisted_D_aux χ n D U hbal hK hc
  refine ⟨u, w, hinj, fun κ f => ?_⟩
  obtain ⟨α, β, R, e, hh⟩ := h κ f
  let c : S ≃ S := (MulAut.conj R⁻¹).toEquiv
  refine ⟨fun i => MulAut.conj R⁻¹ * α i * (MulAut.conj R⁻¹)⁻¹,
    fun i => MulAut.conj R⁻¹ * β i * (MulAut.conj R⁻¹)⁻¹, R,
    e.trans (Equiv.piCongrRight fun _ => Equiv.prodCongr c c), ?_⟩
  intro p f' hp hf
  rw [hh p f' hp hf]
  have e1 : (fun i => twistComm (MulAut.conj R⁻¹ * α i * (MulAut.conj R⁻¹)⁻¹)
        (MulAut.conj R⁻¹ * β i * (MulAut.conj R⁻¹)⁻¹)
        ((e.trans (Equiv.piCongrRight fun _ => Equiv.prodCongr c c)) p i).1
        ((e.trans (Equiv.piCongrRight fun _ => Equiv.prodCongr c c)) p i).2) =
      fun i => R⁻¹ * twistComm (α i) (β i) (e p i).1 (e p i).2 * R⁻¹⁻¹ :=
    funext fun i => (twistComm_conj R⁻¹ _ _ _ _).symm
  rw [e1, prodFin_conj]
  group

end NikolovSegal.RelComm
