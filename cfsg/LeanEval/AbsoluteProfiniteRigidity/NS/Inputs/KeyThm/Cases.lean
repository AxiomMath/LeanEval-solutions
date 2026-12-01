module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Soluble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QSS
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.soluble.Case
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.perfect.Block
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.perfect.Relift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.easy.Perturb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.abelian.Assemble

/-! # The four cases of the inductive step of KT* — nodes `kt-easy`, `kt-abelian`, `kt-soluble`,
`kt-perfect`.  In each, `K` is the subgroup modulo which a solution is given. -/

public section

namespace NikolovSegal.KeyThm

universe u

/-- **Easy case** `[Z,G] ≠ 1`, `K = [Z,G]` (`K ≤ Z ≤ Φ(G)`, `[Z,H] = 1`; perturb `u 0` by `Z`). -/
theorem case_easy (d : ℕ) : ∃ c : ℕ, ∀ (D L : ℕ), c ≤ L → ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ ≠ ⊥ → ∀ K : Subgroup G, K = ⁅Z, (⊤ : Subgroup G)⁆ →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  exact case_easy_proof d

/-- **Abelian case** `[Z,G] = 1`, `N` abelian, `K = N`: solve with `(u 0, z 0)` (affine counting,
`card_nongen_lifts_le`), re-lift `z 1`, `z 2` by Gaschütz. -/
theorem case_abelian (d : ℕ) : ∃ c : ℕ, ∀ (D L : ℕ), c ≤ L → ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ = ⊥ → ∀ K : Subgroup G, K = N →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  refine ⟨2 * d + 1, fun D L hL G _ _ g hg H N Z _ hH hNH hN hZ hZc hNN K hK h hh t htH htg htv => ?_⟩
  rw [hK] at htg htv
  exact Abelian.case_abelian_core d D L hL g hg H N Z hNH hN hZ hZc hNN h t htH htg htv

/-- **Soluble case** `[Z,G] = 1`, `1 ≠ N' ≤ Z`, `K = N'`: `prop71` on the three main tuples
(perturbing the `u`'s), then `exists_zeroChange_lift` on each tuple. -/
theorem case_soluble (d : ℕ) : ∃ c : ℕ, ∀ (D L : ℕ), c ≤ L → ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ ≠ ⊥ → ⁅N, N⁆ ≤ Z → ∀ K : Subgroup G, K = ⁅N, N⁆ →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  exact case_soluble_proof d

/-- **Perfect case** `[Z,G] = 1`, `N = N'`, `K = N`: re-lift all `z i` by Gaschütz, then solve with
the E-block via `qssTwisted`. -/
theorem case_perfect (hTC : TwistedCoverQS.{u}) (d : ℕ) : ∃ D₀ : ℕ, ∀ (D L : ℕ), D₀ ≤ D → d ≤ L →
    ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ = N → ∀ K : Subgroup G, K = N →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  obtain ⟨D₀, hD₀⟩ := qssTwisted hTC
  refine ⟨D₀, ?_⟩
  intro D L hD hL G _ _ g hg H N Z _ hH hNH hN hZ hZc hNN K hK h hh t htH htK htv
  have hK' := hK.symm
  subst hK'
  haveI : N.Normal := hN.1
  have hcen : Z ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top x)
    rw [hZc, Subgroup.mem_bot] at h1
    have h2 := (commutatorElement_eq_one_iff_mul_comm).mp h1
    exact h2.symm
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hMn hZM hMN
    rcases hMN.lt_or_eq with hlt | heq
    · exact Or.inl (le_antisymm (hZ.2.2 M hMn hlt) hZM)
    · exact Or.inr heq
  have hq : ∀ γ δ : Fin D₀ → G, ∀ κ ∈ N, ∃ a b : Fin D₀ → N,
      κ = prodFin fun i => ((a i : G))⁻¹ * ((b i : G))⁻¹ * pconj (a i : G) (γ i) *
        pconj (b i : G) (δ i) := by
    intro γ δ κ hκ
    exact hD₀ G N Z hN.1 hZ.1 hZ.2.1 hcen hNN hmin γ δ κ hκ
  -- Step 1: re-lift all `z i` by Gaschütz
  have hgen : ∃ g' : Fin L → G, Subgroup.closure (Set.range g') = ⊤ := by
    refine ⟨fun j => if hj : (j : ℕ) < d then g ⟨j, hj⟩ else 1, ?_⟩
    rw [eq_top_iff, ← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    exact ⟨⟨i, by omega⟩, by simp⟩
  have step1 : ∀ i : Fin 3, ∃ z' : Fin L → G,
      Subgroup.closure (Set.range (dirElt (t.u i) z')) = ⊤ ∧
        ∀ j, QuotientGroup.mk' N (z' j) = QuotientGroup.mk' N (t.z i j) := by
    intro i
    obtain ⟨b, hb⟩ := gaschutz N hgen (dirElt (t.u i) (t.z i)) (htK i)
    obtain ⟨z', hz1, hz2⟩ := relift (QuotientGroup.mk' N) (t.u i) (t.z i)
      (fun j => dirElt (t.u i) (t.z i) j * (b j : G)) (by
        intro j
        have hb1 : QuotientGroup.mk' N (b j : G) = 1 := (QuotientGroup.eq_one_iff _).mpr (b j).2
        rw [map_mul, hb1, mul_one])
    refine ⟨z', ?_, hz2⟩
    have : dirElt (t.u i) z' = fun j => dirElt (t.u i) (t.z i) j * (b j : G) := funext hz1
    rw [this]; exact hb
  choose z' hz'1 hz'2 using step1
  let s0 : KTDatum G D L := ⟨t.x, t.x', t.u, z'⟩
  have hmap : s0.map (QuotientGroup.mk' N) = t.map (QuotientGroup.mk' N) := by
    simp only [KTDatum.map, s0]
    congr 1
    funext i j
    exact hz'2 i j
  have hv0 : s0.val⁻¹ * h ∈ N := by
    have key : QuotientGroup.mk' N s0.val = QuotientGroup.mk' N t.val := by
      rw [KTDatum.val_map (QuotientGroup.mk' N) s0, KTDatum.val_map (QuotientGroup.mk' N) t, hmap]
    have e1 : QuotientGroup.mk' N (s0.val⁻¹ * h) = 1 := by
      rw [map_mul, map_inv, key, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr htv
    exact (QuotientGroup.eq_one_iff _).mp e1
  -- Step 2: fix the E-block
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  set e : G := prodFin (fun i => pcomm (t.x i) (t.x' i)) with he
  set M : G := prodFin fun i => mainProd (t.u i) (z' i) with hM
  have hs0 : s0.val = e * M := rfl
  have hκ : e⁻¹ * (h * s0.val⁻¹) * e ∈ N := by
    have : h * s0.val⁻¹ = s0.val * (s0.val⁻¹ * h) * s0.val⁻¹ := by group
    have h3 : h * s0.val⁻¹ ∈ N := by
      rw [this]
      exact Subgroup.Normal.conj_mem inferInstance _ hv0 _
    simpa using Subgroup.Normal.conj_mem inferInstance _ h3 e⁻¹
  obtain ⟨a, b, hab⟩ := block_solve N D₀ k hq t.x t.x' _ hκ
  refine ⟨⟨fun i => t.x i * (a i : G), fun i => t.x' i * (b i : G), t.u, z'⟩, ?_, ?_, ?_⟩
  · exact ⟨fun i => H.mul_mem (htH.1 i) (hNH (a i).2), fun i => H.mul_mem (htH.2.1 i) (hNH (b i).2),
      htH.2.2⟩
  · intro i
    rw [sup_bot_eq]
    exact hz'1 i
  · show (prodFin fun i => pcomm (t.x i * (a i : G)) (t.x' i * (b i : G))) * M = h
    rw [hab, ← he, hs0]
    group

end NikolovSegal.KeyThm
