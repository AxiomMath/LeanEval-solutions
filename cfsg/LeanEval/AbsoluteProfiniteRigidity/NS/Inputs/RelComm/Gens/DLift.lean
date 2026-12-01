module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.FppThm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.FourFactors
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Quot
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftAlg
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftFactor
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftBad
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftSlot
import Mathlib.Tactic.Group

/-! # GENS: D-lifting (NS12 Prop `D-lifting`)

Let `E ≤ D ≤ K ≤ G₀` be normal in `G`, `D/E` a product of bad (two-factor) minimal normal
subgroups of `G/E`, and suppose `G = D⟨y_i^{x_ij}⟩` (`k₁` conjugates of each `y_i`).  Then there
are conjugators `x'_{il}` (`k₁·m` of them, `m` depending on `r, d` only), still in `K`, with
`G = E⟨y_i^{x'_il}⟩`.

Proof (NS12): pass to `G/E`; each bad minimal normal `M = S₁ × S₂` of `G/E` lies in `G₀`, so by
`fppThm` (block system of two blocks, `b = 2`) some `y_i` swaps `S₁, S₂`; by `comm_mem_twistSet_four`
and `δ`-boundedness of commutator width in the simple factors, `M = {m⁻¹ y⁻¹ m y}^{*8δ}`.  Group the
`M`'s according to the swapping `y_i`: every `h ∈ D/E` is a product of `≤ 8δ r` elements
`m⁻¹ y_i'⁻¹ m y_i'` with `m ∈ D/E`, `y_i' = y_i^{x_{i0}}`.  Gaschütz (`KeyThm.gaschutz`) applied to
the `r·k₁` conjugates (`d ≤ k₁`, so `G/E` is `r k₁`-generated for `r ≥ 1`) gives `h_j ∈ D/E` with
`⟨h_j w_j⟩ = G/E`; and `h_j w_j ∈ ⟨w_j, y_i'^m⟩`.  This produces `≤ 8δ·r` new `D`-conjugates of
`y_i'` per generator, so `m = 1 + 8δ r` works. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- Distinct minimal normal subgroups commute elementwise. -/
theorem comm_of_distinct_minimal {Q : Type u} [Group Q] {A B : Subgroup Q} [A.Normal] [B.Normal]
    (hA : ∀ P : Subgroup Q, P.Normal → P ≤ A → P = ⊥ ∨ P = A)
    (hB : ∀ P : Subgroup Q, P.Normal → P ≤ B → P = ⊥ ∨ P = B) (hne : A ≠ B) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  have hinf : A ⊓ B = ⊥ := by
    rcases hA (A ⊓ B) inferInstance inf_le_left with h | h
    · exact h
    · have hAB : A ≤ B := inf_eq_left.1 h
      rcases hB A inferInstance hAB with h' | h'
      · rw [h']; exact bot_inf_eq B
      · exact absurd h' hne
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
    refine ⟨?_, ?_⟩
    · have := A.mul_mem ha (Subgroup.Normal.conj_mem ‹A.Normal› a⁻¹ (A.inv_mem ha) b)
      simpa [mul_assoc] using this
    · have := B.mul_mem (Subgroup.Normal.conj_mem ‹B.Normal› b hb a) (B.inv_mem hb)
      simpa [mul_assoc] using this
  rw [hinf, Subgroup.mem_bot] at h1
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

/-- **`dLift` on the quotient.** -/
theorem dLift_quot (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u})
    (hO : NikolovSegal.OutDerivedBound.{u}) (r d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (Q : Type u) [Group Q] [Finite Q] (s : Finset Q), s.card ≤ d →
      Subgroup.closure (s : Set Q) = ⊤ → ∀ y : Fin r → Q,
      commutator Q ⊔ Subgroup.closure (Set.range y) = ⊤ →
      finG0 Q ⊔ Subgroup.closure (Set.range y) = ⊤ →
      ∀ Dq : Subgroup Q, Dq.Normal → Dq ≤ finG0 Q → BadProd Dq →
      ∀ k₁ : ℕ, 0 < k₁ → d ≤ k₁ → ∀ x : Fin r → Fin k₁ → Q,
        Dq ⊔ Subgroup.closure (Set.range (conjFam y x)) = ⊤ →
        ∃ (X : Fin r → Fin (k₁ * m) → Q) (e : Fin r → Fin (k₁ * m) → Dq),
          (∀ i s, ∃ j, X i s = x i j) ∧
          Subgroup.closure (Set.range (conjFam y fun i s => X i s * (e i s : Q))) = ⊤ := by
  classical
  obtain ⟨c0, hc0⟩ := factor_twist hδ
  refine ⟨1 + c0 * r, by omega, ?_⟩
  intro Q _ _ s hs hgen y h1 h2 Dq hDn hDG0 hbad k₁ hk hdk x hDx
  obtain ⟨n, M, hMn, hM0, hMmin, hMnab, hMbad, hMinj, hDeq⟩ := hbad
  have hMG0 : ∀ t, M t ≤ finG0 Q := fun t => (le_iSup M t).trans (hDeq ▸ hDG0)
  set y' : Fin r → Q := fun i => conjFam y x (i, ⟨0, hk⟩) with hy'
  have hdata : ∀ t, ∃ a : Fin r, ∀ h ∈ M t, ∃ m : Fin c0 → Q, (∀ k, m k ∈ M t) ∧
      h = prodFin fun k => tw (m k) (y' a) := by
    intro t
    haveI := hMn t
    obtain ⟨T0, T1, hs0, hs1, hn0, hn1, hcm, hsup, hdich, i, hi⟩ :=
      bad_swap hB hδ hO r y h1 h2 (M t) (hM0 t) (hMmin t) (hMnab t) (hMbad t) (hMG0 t)
    refine ⟨i, fun h hh => ?_⟩
    have hsw := swap_conj (hdich (x i ⟨0, hk⟩)) hi
    obtain ⟨m, hm, hme⟩ := hc0 Q T0 T1 hs0 hs1 hn0 hn1 hcm (y' i)
      (fun s hs => mem_of_cj_eq hsw.1 hs) (fun s hs => mem_of_cj_eq hsw.2 hs) h (hsup ▸ hh)
    exact ⟨m, fun k => hsup ▸ hm k, hme⟩
  choose a ha using hdata
  have hcomm : ∀ s t, s ≠ t → ∀ u ∈ M s, ∀ v ∈ M t, u * v = v * u := by
    intro s t hst
    haveI := hMn s
    haveI := hMn t
    exact comm_of_distinct_minimal (hMmin s) (hMmin t) (fun h => hst (hMinj h))
  have hA := exists_TwP_of_iSup M hMn hcomm y' a ha
  rw [← hDeq] at hA
  rcases Nat.eq_zero_or_pos r with hr | hr
  · -- no generators: `Dq` is trivial
    subst hr
    have hempty : IsEmpty (Fin n) := ⟨fun t => (a t).elim0⟩
    have hD0 : Dq = ⊥ := by rw [hDeq]; exact iSup_of_empty M
    have hrange : ∀ {k : ℕ} (f : Fin 0 × Fin k → Q), Subgroup.closure (Set.range f) = ⊥ := by
      intro k f
      rw [Set.range_eq_empty, Subgroup.closure_empty]
    rw [hD0, hrange, bot_sup_eq] at hDx
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [hrange]
    exact hDx
  · -- at least one generator
    haveI := hDn
    have hL : d ≤ r * k₁ := hdk.trans (Nat.le_mul_of_pos_left k₁ hr)
    obtain ⟨g, hg⟩ := exists_gen_tuple s (hs.trans hL) hgen
    let w : Fin (r * k₁) → Q := fun j => conjFam y x (finProdFinEquiv.symm j)
    have hrw : Set.range w = Set.range (conjFam y x) := by
      have := (finProdFinEquiv (m := r) (n := k₁)).symm.surjective.range_comp (conjFam y x)
      exact this
    have hy : Subgroup.closure (Set.range w) ⊔ Dq = ⊤ := by rw [hrw, sup_comm]; exact hDx
    obtain ⟨b, hb⟩ := KeyThm.gaschutz Dq ⟨g, hg⟩ w hy
    have hb' : ∀ q : Fin r × Fin k₁, ∃ μ : Fin r → Fin c0 → Q, (∀ i k, μ i k ∈ Dq) ∧
        (b (finProdFinEquiv q) : Q) = TwP y' μ := fun q => by
      obtain ⟨μ, hμ, he⟩ := hA (b (finProdFinEquiv q) : Q) (b _).2
      exact ⟨μ, hμ, he⟩
    choose μ hμ hbμ using hb'
    have hΨ : Function.Injective (slotIdx r k₁ c0) := slotIdx_injective r k₁ c0
    let e : Fin r → Fin (k₁ * (1 + c0 * r)) → Dq := fun i =>
      Function.extend (slotIdx r k₁ c0)
        (fun p => (⟨μ (p.1, p.2.1) i p.2.2, hμ _ _ _⟩ : Dq)) (fun _ => 1)
    let X : Fin r → Fin (k₁ * (1 + c0 * r)) → Q := fun i s =>
      if (finProdFinEquiv.symm s).2.val = 0 then x i (finProdFinEquiv.symm s).1 else x i ⟨0, hk⟩
    have he_slot : ∀ i p, (e i (slotIdx r k₁ c0 p) : Q) = μ (p.1, p.2.1) i p.2.2 := by
      intro i p
      simp only [e]
      rw [hΨ.extend_apply]
    have hX_slot : ∀ i p, X i (slotIdx r k₁ c0 p) = x i ⟨0, hk⟩ := by
      intro i p
      simp only [X, slotIdx, Equiv.symm_apply_apply]
      rw [if_neg (by omega)]
    have he_orig : ∀ i j, (e i (finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (1 + c0 * r)))) : Q) = 1 := by
      intro i j
      simp only [e]
      rw [Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => slotIdx_ne r k₁ c0 p j hp)]
      rfl
    have hX_orig : ∀ i j, X i (finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (1 + c0 * r)))) = x i j := by
      intro i j
      simp only [X, Equiv.symm_apply_apply]
      simp
    set C := Subgroup.closure (Set.range (conjFam y fun i s => X i s * (e i s : Q))) with hC
    have hC1 : ∀ i j, conjFam y x (i, j) ∈ C := by
      intro i j
      apply Subgroup.subset_closure
      refine ⟨(i, finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (1 + c0 * r)))), ?_⟩
      dsimp only [conjFam]
      rw [he_orig i j, hX_orig i j]
      simp
    have hC2 : ∀ (q : Fin r × Fin k₁) (k : Fin c0) (i : Fin r), tw (μ q i k) (y' i) ∈ C := by
      intro q k i
      have h3 : (μ q i k)⁻¹ * y' i * μ q i k ∈ C := by
        apply Subgroup.subset_closure
        refine ⟨(i, slotIdx r k₁ c0 (q.1, q.2, k)), ?_⟩
        simp only [conjFam, hX_slot, he_slot]
        simp only [y', conjFam]
        group
      have := C.mul_mem h3 (C.inv_mem (hC1 i ⟨0, hk⟩))
      simpa [tw, y'] using this
    have key : ∀ q : Fin r × Fin k₁, conjFam y x q * (b (finProdFinEquiv q) : Q) ∈ C := by
      intro q
      refine C.mul_mem (hC1 q.1 q.2) ?_
      rw [hbμ q]
      exact prodFin_mem_sub C _ fun i => prodFin_mem_sub C _ fun k => hC2 q k i
    refine ⟨X, e, fun i s => ?_, ?_⟩
    · by_cases h0 : (finProdFinEquiv.symm s).2.val = 0
      · exact ⟨_, if_pos h0⟩
      · exact ⟨⟨0, hk⟩, if_neg h0⟩
    · rw [eq_top_iff, ← hb, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      have := key (finProdFinEquiv.symm j)
      simp only [Equiv.apply_symm_apply] at this
      exact this

theorem dLift (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u})
    (hO : NikolovSegal.OutDerivedBound.{u}) (r d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (G : Type u) [Group G] [Finite G] (s : Finset G), s.card ≤ d →
      Subgroup.closure (s : Set G) = ⊤ →
      ∀ K : Subgroup G, K.Normal → K ≤ finG0 G →
      ∀ y : Fin r → G, K ⊔ Subgroup.closure (Set.range y) = ⊤ →
      commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
      ∀ (D E : Subgroup G) [D.Normal] [E.Normal], E ≤ D → D ≤ K →
      BadProd (D.map (QuotientGroup.mk' E)) →
      ∀ k₁ : ℕ, 0 < k₁ → d ≤ k₁ → ∀ x : Fin r → Fin k₁ → K,
        D ⊔ Subgroup.closure (Set.range (conjFam y fun i j => (x i j : G))) = ⊤ →
        ∃ x' : Fin r → Fin (k₁ * m) → K,
          E ⊔ Subgroup.closure (Set.range (conjFam y fun i j => (x' i j : G))) = ⊤ := by
  obtain ⟨m, hm, H⟩ := dLift_quot hB hδ hO r d
  refine ⟨m, hm, ?_⟩
  intro G _ _ s hs hgen K hKn hK0 y h1 h2 D E hDn hEn hED hDK hbad k₁ hk hdk x hDx
  haveI := hKn
  obtain ⟨s', hs', hg', hKq, hKq0, hK1, hK2⟩ := quot_hyps E s hs hgen K hK0 y h1 h2
  have hsurj : Function.Surjective (QuotientGroup.mk' E) := QuotientGroup.mk'_surjective E
  have hG0 : finG0 (G ⧸ E) ⊔ Subgroup.closure (Set.range (QuotientGroup.mk' E ∘ y)) = ⊤ :=
    eq_top_iff.2 (hK1 ▸ sup_le_sup_right hKq0 _)
  haveI : (D.map (QuotientGroup.mk' E)).Normal := Subgroup.Normal.map hDn _ hsurj
  have hDx' : D.map (QuotientGroup.mk' E) ⊔ Subgroup.closure (Set.range (conjFam
      (QuotientGroup.mk' E ∘ y) fun i j => QuotientGroup.mk' E (x i j : G))) = ⊤ := by
    have := map_sup_eq_top_of_surjective hsurj hDx
    rwa [map_closure_range, comp_conjFam] at this
  obtain ⟨X, e, hXj, hcl⟩ := H (G ⧸ E) s' hs' hg' (QuotientGroup.mk' E ∘ y) hK2 hG0
    (D.map (QuotientGroup.mk' E)) inferInstance ((Subgroup.map_mono hDK).trans hKq0) hbad
    k₁ hk hdk (fun i j => QuotientGroup.mk' E (x i j : G)) hDx'
  choose jj hjj using hXj
  have hcl' : Subgroup.closure (Set.range (conjFam (QuotientGroup.mk' E ∘ y)
      fun i s => QuotientGroup.mk' E ((x i (jj i s) : K) : G) *
        (e i s : G ⧸ E))) = ⊤ := by
    have : (fun i s => X i s * (e i s : G ⧸ E)) =
        fun i s => QuotientGroup.mk' E ((x i (jj i s) : K) : G) * (e i s : G ⧸ E) := by
      funext i s; rw [hjj i s]
    rwa [this] at hcl
  obtain ⟨e', he'⟩ := exists_lift_quot E D y (fun i s => ((x i (jj i s) : K) : G)) e hcl'
  exact ⟨fun i s => ⟨((x i (jj i s) : K) : G) * (e' i s : G),
    K.mul_mem (x i (jj i s)).2 (hDK (e' i s).2)⟩, he'⟩

end NikolovSegal.RelComm
