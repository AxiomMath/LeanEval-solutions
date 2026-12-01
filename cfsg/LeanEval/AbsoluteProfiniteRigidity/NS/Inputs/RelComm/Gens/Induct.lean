module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Step
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Fpp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Quot

/-! # GENS: induction along a good chief series (NS12 Thm `gens`, the inductions on `|K|`)

`chain_lift`: if `L ≤ K` has a `GoodChain` and the conjugates `y_i^{x_ij}` generate `G` modulo `L`,
then they can be perturbed by elements of `L` to generate `G`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem chain_lift {r d k₀ : ℕ} (hstep : StepProp.{u} r d k₀) {G : Type u} [Group G]
    {L : Subgroup G} (hc : GoodChain G L) :
    ∀ [Finite G] (s : Finset G), s.card ≤ d → Subgroup.closure (s : Set G) = ⊤ →
    ∀ K : Subgroup G, K.Normal → K ≤ finG0 G → L ≤ K →
    ∀ y : Fin r → G, K ⊔ Subgroup.closure (Set.range y) = ⊤ →
    commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
    ∀ k : ℕ, k₀ ≤ k → ∀ x : Fin r → Fin k → G,
      L ⊔ Subgroup.closure (Set.range (conjFam y x)) = ⊤ →
      ∃ e : Fin r → Fin k → L,
        Subgroup.closure (Set.range (conjFam y fun i j => x i j * (e i j : G))) = ⊤ := by
  induction hc with
  | bot G =>
    intro _ s hs hg K hK hK0 hLK y h1 h2 k hk x hx
    refine ⟨fun _ _ => 1, ?_⟩
    simpa [conjFam] using hx
  | step G L N hNb hNL hmin hgood hc ih =>
    classical
    intro hfin s hs hg K hK hK0 hLK y h1 h2 k hk x hx
    set f : G →* G ⧸ N := QuotientGroup.mk' N with hf
    have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective N
    obtain ⟨s', hs', hg', hKn', hK0', h1', h2'⟩ := quot_hyps N s hs hg K hK0 y h1 h2
    have hx' : L.map f ⊔ Subgroup.closure (Set.range (conjFam (f ∘ y) fun i j => f (x i j))) = ⊤ := by
      rw [← comp_conjFam, ← map_closure_range]; exact map_sup_eq_top_of_surjective hsurj hx
    obtain ⟨e, he⟩ := ih s' hs' hg' (K.map f) hKn' hK0'
      (Subgroup.map_mono hLK) (f ∘ y) h1' h2' k hk _ hx'
    obtain ⟨e', hN⟩ := exists_lift_quot N L y x e he
    obtain ⟨n, hn⟩ := hstep G s hs hg K hK hK0 y h1 h2 N hNb hmin (hNL.trans hLK) hgood k hk
      (fun i j => x i j * (e' i j : G)) hN
    refine ⟨fun i j => ⟨(e' i j : G) * (n i j : G), L.mul_mem (e' i j).2 (hNL (n i j).2)⟩, ?_⟩
    simpa [mul_assoc] using hn

/-- Zone 1: a good chain of `K/D` in `G/D` gives conjugators in `K` with `G = D⟨y^x⟩`. -/
theorem chain_lift_quot {r d k₀ : ℕ} (hstep : StepProp.{u} r d k₀) {G : Type u} [Group G] [Finite G]
    (s : Finset G) (hs : s.card ≤ d) (hg : Subgroup.closure (s : Set G) = ⊤)
    (K : Subgroup G) [hK : K.Normal] (hK0 : K ≤ finG0 G) (D : Subgroup G) [D.Normal]
    (hc : GoodChain (G ⧸ D) (K.map (QuotientGroup.mk' D)))
    (y : Fin r → G) (h1 : K ⊔ Subgroup.closure (Set.range y) = ⊤)
    (h2 : commutator G ⊔ Subgroup.closure (Set.range y) = ⊤) (k : ℕ) (hk0 : 0 < k) (hk : k₀ ≤ k) :
    ∃ a : Fin r → Fin k → K,
      D ⊔ Subgroup.closure (Set.range (conjFam y fun i j => (a i j : G))) = ⊤ := by
  classical
  obtain ⟨s', hs', hg', hKn', hK0', h1', h2'⟩ := quot_hyps D s hs hg K hK0 y h1 h2
  have hx : (K.map (QuotientGroup.mk' D)) ⊔ Subgroup.closure (Set.range
      (conjFam (QuotientGroup.mk' D ∘ y) fun (_ : Fin r) (_ : Fin k) => (1 : G ⧸ D))) = ⊤ := by
    have hr : Set.range (conjFam (QuotientGroup.mk' D ∘ y) fun (_ : Fin r) (_ : Fin k) =>
        (1 : G ⧸ D)) = Set.range (QuotientGroup.mk' D ∘ y) := by
      ext z
      constructor
      · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨i, by simp [conjFam]⟩
      · rintro ⟨i, rfl⟩; exact ⟨(i, ⟨0, hk0⟩), by simp [conjFam]⟩
    rw [hr]; exact h1'
  obtain ⟨e, he⟩ := chain_lift hstep hc s' hs' hg' (K.map (QuotientGroup.mk' D)) hKn' hK0' le_rfl
    (QuotientGroup.mk' D ∘ y) h1' h2' k hk _ hx
  obtain ⟨a, ha⟩ := exists_lift_quot D K y (fun _ _ => 1) e (by simpa using he)
  exact ⟨fun i j => ⟨1 * (a i j : G), by simpa using (a i j).2⟩, by simpa using ha⟩

end NikolovSegal.RelComm
