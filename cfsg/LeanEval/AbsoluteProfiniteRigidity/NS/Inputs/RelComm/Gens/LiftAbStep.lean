module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftAb

/-! # GENS, abelian chief factors (NS07 Prop. 5.1(i), NS12 Prop. `prop5.1new`(i))

`FspC N y R` is the cardinality form of the "fixed space property" of NS12 §2: the centralizer
of `y` in `N` has at most `|N|^{1 - 1/(2R)}` elements.  If at least `2Rd + 1` of the `y_j` have
it, some `N`-conjugate tuple `y_j^{a_j}` generates `G` (counting with `card_nongen_conj_lifts_le`
at `Z = ⊥`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- Fixed-space property, cardinality form: `|C_N(y)|^{2R} ≤ |N|^{2R-1}`. -/
def FspC (N : Subgroup G) (y : G) (R : ℕ) : Prop :=
  Nat.card {n : N // (n : G) * y = y * (n : G)} ^ (2 * R) ≤ Nat.card N ^ (2 * R - 1)

theorem exists_gen_conj_lift_ab [Finite G] {d L R : ℕ} (hR : 1 ≤ R) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N : Subgroup G) [N.Normal]
    (hNab : ⁅N, N⁆ = ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (y : Fin L → G) (hy : Subgroup.closure (Set.range y) ⊔ N = ⊤)
    (J : Finset (Fin L)) (hJ : ∀ j ∈ J, FspC N (y j) R) (hJd : 2 * R * d < J.card) :
    ∃ a : Fin L → N,
      Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) = ⊤ := by
  classical
  by_contra hcon
  push_neg at hcon
  have hcon' : ∀ a : Fin L → N,
      Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) ≠ ⊤ := hcon
  set n := Nat.card N with hn
  have hnpos : 0 < n := Nat.card_pos
  by_cases hn1 : n = 1
  · have hN : N = ⊥ := Subgroup.card_eq_one.mp hn1
    apply hcon' (fun _ => 1)
    have : Subgroup.closure (Set.range y) = ⊤ := by
      simpa [hN] using hy
    simpa using this
  have hn2 : 2 ≤ n := by omega
  have hbad := card_nongen_conj_lifts_le g hg N ⊥ bot_le bot_le hNab.le
    (by
      intro M hM _ hMN
      rcases hmin M hM hMN with h | h
      · exact Or.inl h
      · exact Or.inr h) y hy
  have hq : Nat.card (N ⧸ (⊥ : Subgroup G).subgroupOf N) = n := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((⊥ : Subgroup G).subgroupOf N)
    have h2 : Nat.card ((⊥ : Subgroup G).subgroupOf N) = 1 := by
      rw [Subgroup.bot_subgroupOf]; simp
    rw [h2, mul_one] at h1
    exact h1.symm
  have hfac : ∀ j, Nat.card {m : N // (m : G)⁻¹ * (y j)⁻¹ * (m : G) * y j ∈ (⊥ : Subgroup G)} =
      Nat.card {m : N // (m : G) * y j = y j * (m : G)} := by
    intro j
    refine Nat.card_congr (Equiv.subtypeEquivRight fun m => ?_)
    rw [Subgroup.mem_bot]
    constructor
    · intro h
      calc (m : G) * y j = y j * (m : G) * ((m : G)⁻¹ * (y j)⁻¹ * (m : G) * y j) := by group
        _ = _ := by rw [h, mul_one]
    · intro h
      calc (m : G)⁻¹ * (y j)⁻¹ * (m : G) * y j = (m : G)⁻¹ * (y j)⁻¹ * ((m : G) * y j) := by
            rw [mul_assoc _ (m : G)]
        _ = 1 := by rw [h]; group
  rw [hq] at hbad
  simp_rw [hfac] at hbad
  set c : Fin L → ℕ := fun j => Nat.card {m : N // (m : G) * y j = y j * (m : G)} with hc
  have hcle : ∀ j, c j ≤ n := fun j => Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have htot : Nat.card {a : Fin L → N //
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) ≠ ⊤} = n ^ L := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hcon')]
    rw [Nat.card_fun]; simp [hn]
  rw [htot] at hbad
  have h1 : (n ^ L) ^ (2 * R) ≤ (n ^ d * ∏ j, c j) ^ (2 * R) := Nat.pow_le_pow_left hbad _
  rw [mul_pow, ← Finset.prod_pow] at h1
  have hJc : ∏ j ∈ J, c j ^ (2 * R) ≤ (n ^ (2 * R - 1)) ^ J.card :=
    Finset.prod_le_pow_card _ _ _ fun j hj => hJ j hj
  have hJc' : ∏ j ∈ Jᶜ, c j ^ (2 * R) ≤ (n ^ (2 * R)) ^ (Jᶜ).card :=
    Finset.prod_le_pow_card _ _ _ fun j _ => Nat.pow_le_pow_left (hcle j) _
  rw [← Finset.prod_mul_prod_compl J] at h1
  have h2 : (n ^ L) ^ (2 * R) ≤ (n ^ d) ^ (2 * R) *
      ((n ^ (2 * R - 1)) ^ J.card * (n ^ (2 * R)) ^ (Jᶜ).card) :=
    h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hJc hJc'))
  rw [Finset.card_compl, Fintype.card_fin] at h2
  have hJL : J.card ≤ L := by simpa using Finset.card_le_univ J
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, L = J.card + m := ⟨L - J.card, by omega⟩
  have hm' : L - J.card = m := by omega
  rw [hm'] at h2
  simp only [← pow_mul, ← pow_add] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp h2
  have hk := hJd
  set k := J.card
  have e1 : 2 * (R' + 1) - 1 = 2 * R' + 1 := by omega
  rw [e1, hm] at h3
  nlinarith

end NikolovSegal.RelComm
