module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.PerM
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Count
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Sum

/-! # Lifting generation by conjugation at a non-abelian chief factor (NS07 Prop 5.1(ii))

NS07 I, Proposition 5.1(ii) = NS12 Proposition `prop5.1new`(ii).  `N = T₁ × ⋯ × Tₙ` minimal normal,
non-abelian, `n ≥ 3` ("not bad"), `⟨y⟩N = G`, and at least `k` of the `yⱼ` have the `ε`-fixed-point
property (`ε = p/q`) on every `G`-invariant block system of the factors `Tᵢ` (with `≥ 2` blocks;
the singletons are one such system): they move at least `ε·#blocks` blocks (NS07 §5 uses the
block action for diagonal-type supplements).  If `kε ≥ C` (with `C` depending on `d = d(G)` and on the
Mann–Shalev constant), some `N`-conjugate tuple `yⱼ^{aⱼ}` generates `G`.

Proof (NS07 §5): union bound over the maximal subgroups `M` with `M ⊔ N = ⊤`
(`card_nongen_le_sum`), `#{a : yᵃ ∈ M}` via `card_conj_mem_eq`; classify `D = M ∩ N`:
`D = 1` (complements, `≤ |N|^d`: `KeyThm.card_complements_le`), product type (`D = ∏ Rᵢ`, counted by
Mann–Shalev `hM` applied to `N_G(T₁)/C_G(T₁)`), diagonal type (Scott's lemma
`subdirect_simple_eq_diag`, counted by `|Aut T| ≤ |T|^c`, `autBound_of_boundedGen`); bound
`v(M) ≤ e^{-kε/2}|N|^m` by NS07 Lemma `subdirect` (`card_fix_mul_card_comm_le`); sum
`∑_{e ≥ 2} e^{2-kε/2} < 1`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem exists_gen_conj_lift_nonab (hM : MaxSubgroupGrowthASWeak.{u})
    (hB : NikolovSegal.BoundedGenSimple.{u}) (d : ℕ) :
    ∃ C : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → ¬ IsMulCommutative N →
      ∀ (n : ℕ) (T : Fin n → Subgroup G), 3 ≤ n →
      (∀ i, T i ≤ N) → (∀ i, IsSimpleGroup (T i)) → (∀ i, ¬ IsMulCommutative (T i)) →
      (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) →
      (⨆ i, T i) = N → Nat.card N = ∏ i, Nat.card (T i) →
      (∀ (x : G) (i : Fin n), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) →
      ∀ (L : ℕ) (y : Fin L → G), Subgroup.closure (Set.range y) ⊔ N = ⊤ →
      ∀ (p q : ℕ), 0 < p → 0 < q →
        (∀ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b → Function.Surjective β → BlockInvariant T β →
          ∃ J : Finset (Fin L), C * q ≤ p * J.card ∧
            ∀ j ∈ J, p * b ≤ q * movedBlocks T β (y j)) →
        ∃ a : Fin L → N,
          Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) = ⊤ := by
  obtain ⟨K, hK⟩ := exists_card_coatoms_le hM hB d
  refine ⟨4 * (K + 2), ?_⟩
  intro G _ _ g hg N hNnorm hNn hN hNab n T h3 hTN hTs hTab hTc hTj hTcard hTperm L y hy p q hp hq hbl
  have hS : NonabSetup N T := ⟨hNnorm, hNn, hN, hNab, h3, hTN, hTs, hTab, hTc, hTj, hTcard,
    hTperm⟩
  haveI := hS.normal
  -- `p ≤ q`
  have hpq : p ≤ q := by
    obtain ⟨J, hC, hJ⟩ := hbl n id (by omega) Function.surjective_id hS.blockInvariant_id
    rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp at hC; omega
    · have h1 := hJ j hj
      have h2 : movedBlocks T (id : Fin n → Fin n) (y j) ≤ n := by
        unfold movedBlocks
        refine (Finite.card_subtype_le _).trans ?_
        simp
      have h4 : p * n ≤ q * n := h1.trans (Nat.mul_le_mul_left _ h2)
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
  set ε : ℝ := min ((p : ℝ) / q) (1 / 2) with hε
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hσ0 : (0 : ℝ) ≤ ε / 2 := by positivity
  have hJM : ∀ M : Subgroup G, IsCoatom M ∧ M ⊔ N = ⊤ → ∃ J : Finset (Fin L),
      (K : ℝ) + 2 ≤ J.card * (ε / 2) ∧ ∀ j ∈ J,
        (Nat.card {a : N // ((a : G))⁻¹ * y j * (a : G) ∈ M} : ℝ) ≤
          Nat.card N * (M.index : ℝ) ^ (-(ε / 2)) := by
    rintro M ⟨hMc, hMN⟩
    obtain ⟨b, β, hb, hβ, hinv, hbound⟩ : ∃ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b ∧
        Function.Surjective β ∧ BlockInvariant T β ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ y : G, ε * b ≤ movedBlocks T β y →
          (Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} : ℝ) ≤
            Nat.card N * (M.index : ℝ) ^ (-(ε / 2)) := by
      by_cases hP : IsProdType N T M
      · exact exists_block_bound_prod hS M hMc hMN hP
      · exact exists_block_bound_diag hS M hMc hMN hP
    obtain ⟨J, hC, hJ⟩ := hbl b β hb hβ hinv
    refine ⟨J, ?_, fun j hj => hbound ε hε0 hε2 _ ?_⟩
    · have hC' : (4 * ((K : ℝ) + 2)) * q ≤ p * J.card := by exact_mod_cast hC
      rcases le_total ((p : ℝ) / q) (1 / 2) with h | h
      · have : ε = (p : ℝ) / q := min_eq_left h
        rw [this]
        have h4 : (4 * ((K : ℝ) + 2)) ≤ p * J.card / q := by rw [le_div_iff₀ hqR]; exact hC'
        have h5 : (J.card : ℝ) * ((p : ℝ) / q / 2) = (p * J.card / q) / 2 := by ring
        rw [h5]; linarith
      · have : ε = 1 / 2 := min_eq_right h
        rw [this]
        have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
        have : (4 * ((K : ℝ) + 2)) ≤ J.card := by
          by_contra hlt
          push Not at hlt
          nlinarith [mul_le_mul_of_nonneg_left hlt.le (le_of_lt hpR),
            (Nat.cast_nonneg J.card : (0:ℝ) ≤ J.card)]
        nlinarith
    · have h' : (p : ℝ) * b ≤ q * movedBlocks T β (y j) := by exact_mod_cast hJ j hj
      calc ε * b ≤ ((p : ℝ) / q) * b := by gcongr; exact min_le_left _ _
        _ ≤ movedBlocks T β (y j) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hqR]; linarith
  choose! J hJ1 hJ2 using hJM
  exact exists_gen_of_counts N y hy K (ε / 2) J (hK G g hg N n T hS)
    (fun M hMc hMN j hj => hJ2 M ⟨hMc, hMN⟩ j hj) hσ0 (fun M hMc hMN => hJ1 M ⟨hMc, hMN⟩)

end NikolovSegal.RelComm
