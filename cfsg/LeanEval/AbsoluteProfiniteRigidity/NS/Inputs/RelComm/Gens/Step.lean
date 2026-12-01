module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.FppThm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.LiftAbStep
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Blocks

/-! # GENS: one lifting step through a minimal normal subgroup (NS12 Thm `gens`, (*) and last part)

`StepProp r d k₀`: if `N ≤ K ≤ G₀` is a minimal normal subgroup of `G` which is abelian or not
bad, `⟨y⟩N`-conditions as in `gens`, and `N ⟨y_i^{x_{ij}}⟩ = G` with `≥ k₀` conjugators per `y_i`,
then the conjugators can be perturbed by elements of `N` so that the conjugates generate `G`.
Proof: `fppThm` gives (for each block system) an index `i` whose `k` conjugates all have the
fixed-point property (the property is conjugation invariant), then `exists_gen_conj_lift_ab`
(abelian: `2·R·d < k`), resp. `exists_gen_conj_lift_nonab` with `p = 1, q = R` (`C·R ≤ k`);
the central abelian case uses `G' ≤ ⟨z⟩`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open scoped commutatorElement

/-- The statement of one lifting step, with the nature of `N` given by the predicate `P`. -/
def StepPropFor (P : ∀ {G : Type u} [Group G], Subgroup G → Prop) (r d k₀ : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (s : Finset G), s.card ≤ d →
    Subgroup.closure (s : Set G) = ⊤ →
    ∀ K : Subgroup G, K.Normal → K ≤ finG0 G →
    ∀ y : Fin r → G, K ⊔ Subgroup.closure (Set.range y) = ⊤ →
    commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → N ≤ K → P N →
    ∀ k : ℕ, k₀ ≤ k → ∀ x : Fin r → Fin k → G,
      N ⊔ Subgroup.closure (Set.range (conjFam y x)) = ⊤ →
      ∃ n : Fin r → Fin k → N,
        Subgroup.closure (Set.range (conjFam y fun i j => x i j * (n i j : G))) = ⊤

/-- The statement of one lifting step. -/
def StepProp (r d k₀ : ℕ) : Prop :=
  StepPropFor.{u} (fun N => IsMulCommutative N ∨ NonabBig N) r d k₀

theorem StepPropFor.mono {P : ∀ {G : Type u} [Group G], Subgroup G → Prop} {r d a b : ℕ}
    (h : StepPropFor.{u} P r d a) (hab : a ≤ b) : StepPropFor.{u} P r d b :=
  fun G _ _ s hs hg K hK hK0 y h1 h2 N _ hN hmin hNK hP k hk x hx =>
    h G s hs hg K hK hK0 y h1 h2 N hN hmin hNK hP k (hab.trans hk) x hx

theorem FspC_conj {G : Type u} [Group G] {N : Subgroup G} [hN : N.Normal] {y : G} {R : ℕ}
    (h : FspC N y R) (x : G) : FspC N (x⁻¹ * y * x) R := by
  have hcard : Nat.card {n : N // (n : G) * (x⁻¹ * y * x) = (x⁻¹ * y * x) * (n : G)} =
      Nat.card {n : N // (n : G) * y = y * (n : G)} := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun n => ⟨⟨x * (n.1 : G) * x⁻¹, by
            simpa [mul_assoc] using hN.conj_mem _ n.1.2 x⟩, ?_⟩
        invFun := fun n => ⟨⟨x⁻¹ * (n.1 : G) * x, by
            simpa [mul_assoc] using hN.conj_mem _ n.1.2 x⁻¹⟩, ?_⟩
        left_inv := fun n => by ext; simp [mul_assoc]
        right_inv := fun n => by ext; simp [mul_assoc] }
    · have := n.2
      calc x * (n.1 : G) * x⁻¹ * y = x * ((n.1 : G) * (x⁻¹ * y * x)) * x⁻¹ := by group
        _ = x * ((x⁻¹ * y * x) * (n.1 : G)) * x⁻¹ := by rw [this]
        _ = y * (x * (n.1 : G) * x⁻¹) := by group
    · have := n.2
      calc x⁻¹ * (n.1 : G) * x * (x⁻¹ * y * x) = x⁻¹ * ((n.1 : G) * y) * x := by group
        _ = x⁻¹ * (y * (n.1 : G)) * x := by rw [this]
        _ = (x⁻¹ * y * x) * (x⁻¹ * (n.1 : G) * x) := by group
  unfold FspC at h ⊢
  rwa [hcard]

theorem commutator_eq_bot_of_isMulCommutative {G : Type u} [Group G] {N : Subgroup G}
    (h : IsMulCommutative N) : ⁅N, N⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot]
  have := h.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
  have h2 := congrArg Subtype.val this
  simp only [Subgroup.coe_mul] at h2
  rw [commutatorElement_def, h2]; group

theorem commutator_le_of_central_sup {G : Type u} [Group G] {A N : Subgroup G} [N.Normal]
    (hN : N ≤ Subgroup.center G) (h : A ⊔ N = ⊤) : commutator G ≤ A := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have ha : a ∈ A ⊔ N := h ▸ Subgroup.mem_top a
  have hb : b ∈ A ⊔ N := h ▸ Subgroup.mem_top b
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ha
  obtain ⟨v, hv, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hb
  have hn' := Subgroup.mem_center_iff.1 (hN hn)
  have hm' := Subgroup.mem_center_iff.1 (hN hm)
  have e : ⁅u * n, v * m⁆ = ⁅u, v⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    have e1 : n * (v * m) * n⁻¹ = v * m := by rw [← hn' (v * m)]; simp
    have e2 : m * u⁻¹ * m⁻¹ = u⁻¹ := by rw [← hm' u⁻¹]; simp
    calc u * n * (v * m) * (u * n)⁻¹ * (v * m)⁻¹
        = u * (n * (v * m) * n⁻¹) * u⁻¹ * (m⁻¹ * v⁻¹) := by group
      _ = u * v * (m * u⁻¹ * m⁻¹) * v⁻¹ := by rw [e1]; group
      _ = u * v * u⁻¹ * v⁻¹ := by rw [e2]
  rw [e, commutatorElement_def]
  exact A.mul_mem (A.mul_mem (A.mul_mem hu hv) (A.inv_mem hu)) (A.inv_mem hv)

/-- Abelian chief factors (NS07 Prop 5.1(i); `exists_gen_conj_lift_ab`).  Proof: if `N` is central,
`⟨z⟩ N = G` gives `G' ≤ ⟨z⟩` hence `⟨z⟩ = G'⟨y⟩ = G`; otherwise `fppThm` gives an index `i`
with `FspC N (y i) R`, which is conjugation invariant, so the `k` conjugates of `y i` (`k > 2Rd`)
have it, and `exists_gen_conj_lift_ab` applies. -/
theorem step_lift_ab (hB : NikolovSegal.BoundedGenSimple.{u})
    (hδ : KeyThm.QuasisimpleCommWidth.{u}) (hO : NikolovSegal.OutDerivedBound.{u}) (r d : ℕ) :
    ∃ k₀ : ℕ, StepPropFor.{u} (fun N => IsMulCommutative N) r d k₀ := by
  obtain ⟨R, hR, hfpp⟩ := fppThm hB hδ hO r
  refine ⟨2 * R * d + 1, ?_⟩
  intro G _ _ s hs hg K hK hK0 y h1 h2 N _ hN hmin hNK hcomm k hk x hx
  classical
  have hNab : ⁅N, N⁆ = ⊥ := commutator_eq_bot_of_isMulCommutative hcomm
  by_cases hcen : N ≤ Subgroup.center G
  · -- central case
    refine ⟨fun _ _ => 1, ?_⟩
    have hA : Subgroup.closure (Set.range (conjFam y fun i j => x i j * ((1 : N) : G))) =
        Subgroup.closure (Set.range (conjFam y x)) := by simp
    rw [hA]
    set A := Subgroup.closure (Set.range (conjFam y x)) with hAdef
    have hcA : commutator G ≤ A := commutator_le_of_central_sup hcen (by rw [sup_comm]; exact hx)
    have hk0 : 0 < k := by omega
    have hyA : ∀ i, y i ∈ A := by
      intro i
      have hz : conjFam y x (i, ⟨0, hk0⟩) ∈ A := Subgroup.subset_closure ⟨_, rfl⟩
      have hc : ⁅(conjFam y x (i, ⟨0, hk0⟩))⁻¹, x i ⟨0, hk0⟩⁆ ∈ A :=
        hcA (by
          rw [commutator_def]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      have : y i = conjFam y x (i, ⟨0, hk0⟩) *
          ⁅(conjFam y x (i, ⟨0, hk0⟩))⁻¹, x i ⟨0, hk0⟩⁆ := by
        simp only [conjFam, commutatorElement_def]; group
      rw [this]; exact A.mul_mem hz hc
    rw [eq_top_iff, ← h2]
    refine sup_le hcA ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hyA i
  · -- non-central case
    have hG0 : finG0 G ⊔ Subgroup.closure (Set.range y) = ⊤ :=
      eq_top_iff.2 (h1 ▸ sup_le_sup_right hK0 _)
    obtain ⟨i0, hi0⟩ := (hfpp G y h2 hG0 N hN hmin).1 hNab hcen
    let g : Fin s.card → G := fun i => ((s.equivFin.symm i : s) : G)
    have hgs : Subgroup.closure (Set.range g) = ⊤ := by
      have : Set.range g = (s : Set G) := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
        · intro hz; exact ⟨s.equivFin ⟨z, hz⟩, by simp [g]⟩
      rw [this]; exact hg
    let e : Fin (r * k) ≃ Fin r × Fin k := finProdFinEquiv.symm
    let y' : Fin (r * k) → G := conjFam y x ∘ e
    have hy' : Subgroup.closure (Set.range y') ⊔ N = ⊤ := by
      have : Set.range y' = Set.range (conjFam y x) := e.surjective.range_comp _
      rw [this, sup_comm]; exact hx
    let J : Finset (Fin (r * k)) := Finset.univ.image fun j : Fin k => finProdFinEquiv (i0, j)
    have hJcard : J.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using finProdFinEquiv.injective h)]
      simp
    have hJ : ∀ j ∈ J, FspC N (y' j) R := by
      intro j hj
      obtain ⟨jj, -, rfl⟩ := Finset.mem_image.1 hj
      simpa [y', e, conjFam] using FspC_conj hi0 (x i0 jj)
    have hJd : 2 * R * s.card < J.card := by
      rw [hJcard]; nlinarith [Nat.mul_le_mul_left (2 * R) hs]
    obtain ⟨a, ha⟩ := exists_gen_conj_lift_ab hR g hgs N hNab hmin y' hy' J hJ hJd
    refine ⟨fun i j => a (finProdFinEquiv (i, j)), ?_⟩
    have : (fun j' => ((a j' : G))⁻¹ * y' j' * (a j' : G)) =
        conjFam y (fun i j => x i j * ((a (finProdFinEquiv (i, j)) : N) : G)) ∘ e := by
      funext j'
      have hj : finProdFinEquiv (e j') = j' := Equiv.apply_symm_apply _ _
      simp only [Function.comp_apply, y', conjFam, Prod.mk.eta, hj]
      group
    rw [this, e.surjective.range_comp] at ha
    exact ha

/-- Non-abelian, not bad chief factors (NS07 Prop 5.1(ii); `exists_gen_conj_lift_nonab`).
Proof: `exists_simple_factors` gives `(n, T)`, `n ≥ 3` by `NonabBig`; take `p = 1`, `q = R` (from
`fppThm`) and `J` = the `k` conjugates of the `y i` that `fppThm` supplies for the given block
system (`movedBlocks` is conjugation invariant); `C·R ≤ k`. -/
theorem step_lift_nonab (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (hδ : KeyThm.QuasisimpleCommWidth.{u}) (hO : NikolovSegal.OutDerivedBound.{u}) (r d : ℕ) :
    ∃ k₀ : ℕ, StepPropFor.{u} (fun N => ¬ IsMulCommutative N ∧ NonabBig N) r d k₀ := by
  classical
  obtain ⟨R, hR, hfpp⟩ := fppThm hB hδ hO r
  obtain ⟨C, hC⟩ := exists_gen_conj_lift_nonab hM hB d
  refine ⟨C * R, ?_⟩
  intro G _ _ s hs hg K hK hK0 y h1 h2 N _ hN hmin hNK hP k hk x hx
  obtain ⟨hnc, hbig⟩ := hP
  have hG0 : finG0 G ⊔ Subgroup.closure (Set.range y) = ⊤ :=
    eq_top_iff.2 (h1 ▸ sup_le_sup_right hK0 _)
  have hNG0 : N ≤ finG0 G := hNK.trans hK0
  obtain ⟨n, T, hTN, hTs, hTab, hTc, hTsup, hTcard, hTconj, -⟩ :=
    exists_simple_factors N hN hmin hnc
  have h3 : 3 ≤ n := hbig n T hTN hTs hTab hTc hTsup hTcard hTconj
  let g : Fin d → G := fun i =>
    if h : (i : ℕ) < s.card then ((s.equivFin.symm ⟨i, h⟩ : s) : G) else 1
  have hgs : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hg, Subgroup.closure_le]
    intro z hz
    apply Subgroup.subset_closure
    refine ⟨⟨(s.equivFin ⟨z, hz⟩ : ℕ), lt_of_lt_of_le (s.equivFin ⟨z, hz⟩).2 hs⟩, ?_⟩
    simp only [g]
    rw [dif_pos (s.equivFin ⟨z, hz⟩).2]
    simp
  let e : Fin (r * k) ≃ Fin r × Fin k := finProdFinEquiv.symm
  let y' : Fin (r * k) → G := conjFam y x ∘ e
  have hy' : Subgroup.closure (Set.range y') ⊔ N = ⊤ := by
    have : Set.range y' = Set.range (conjFam y x) := e.surjective.range_comp _
    rw [this, sup_comm]; exact hx
  have hbl : ∀ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b → Function.Surjective β → BlockInvariant T β →
      ∃ J : Finset (Fin (r * k)), C * R ≤ 1 * J.card ∧
        ∀ j ∈ J, 1 * b ≤ R * movedBlocks T β (y' j) := by
    intro b β hb hsurj hinv
    obtain ⟨i0, hi0⟩ := (hfpp G y h2 hG0 N hN hmin).2 hnc hNG0 n T hTN hTs hTab hTc hTsup hTcard
      hTconj b β hb hsurj hinv
    refine ⟨Finset.univ.image fun j : Fin k => finProdFinEquiv (i0, j), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _
        (fun a b h => by simpa using finProdFinEquiv.injective h)]
      simpa using hk
    · intro j hj
      obtain ⟨jj, -, rfl⟩ := Finset.mem_image.1 hj
      have : y' (finProdFinEquiv (i0, jj)) = (x i0 jj)⁻¹ * y i0 * x i0 jj := by
        simp [y', e, conjFam]
      rw [this, movedBlocks_conj hsurj hTconj hinv]
      simpa using hi0
  obtain ⟨a, ha⟩ := hC G g hgs N hN hmin hnc n T h3 hTN hTs hTab hTc hTsup hTcard hTconj (r * k) y'
    hy' 1 R one_pos (by omega) hbl
  refine ⟨fun i j => a (finProdFinEquiv (i, j)), ?_⟩
  have : (fun j' => ((a j' : G))⁻¹ * y' j' * (a j' : G)) =
      conjFam y (fun i j => x i j * ((a (finProdFinEquiv (i, j)) : N) : G)) ∘ e := by
    funext j'
    have hj : finProdFinEquiv (e j') = j' := Equiv.apply_symm_apply _ _
    simp only [Function.comp_apply, y', conjFam, Prod.mk.eta, hj]
    group
  rw [this, e.surjective.range_comp] at ha
  exact ha

/-- **One lifting step** (NS12 Thm `gens`; Prop `prop5.1new`). -/
theorem step_lift (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (hδ : KeyThm.QuasisimpleCommWidth.{u}) (hO : NikolovSegal.OutDerivedBound.{u}) (r d : ℕ) :
    ∃ k₀ : ℕ, StepProp.{u} r d k₀ := by
  obtain ⟨a, ha⟩ := step_lift_ab hB hδ hO r d
  obtain ⟨b, hb⟩ := step_lift_nonab hM hB hδ hO r d
  refine ⟨max a b, ?_⟩
  have ha' := ha.mono (le_max_left a b)
  have hb' := hb.mono (le_max_right a b)
  intro G _ _ s hs hg K hK hK0 y h1 h2 N _ hN hmin hNK hP k hk x hx
  by_cases hc : IsMulCommutative N
  · exact ha' G s hs hg K hK hK0 y h1 h2 N hN hmin hNK hc k hk x hx
  · exact hb' G s hs hg K hK hK0 y h1 h2 N hN hmin hNK
      ⟨hc, hP.resolve_left hc⟩ k hk x hx

end NikolovSegal.RelComm
