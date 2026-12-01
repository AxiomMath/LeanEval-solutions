module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.SolCount
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift

/-! # Assembly of the zero-change lift — node `kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- Coercion of `pmap` to `G`. -/
theorem coe_pmap {N : Subgroup G} [N.Normal] {L : ℕ} (ξ : Fin L → G) (β : Fin L → N) :
    (pmap N ξ β : G) = prodFin fun j => pcomm (ξ j) (β j : G) := by
  unfold pmap
  have := map_list_prod N.subtype (List.ofFn fun j => theta N (ξ j) (β j))
  simpa [List.map_ofFn, Function.comp_def, theta] using this

theorem take_ofFn_congr {α : Type*} {n : ℕ} (f f' : Fin n → α) (j : ℕ)
    (h : ∀ i : Fin n, i.val < j → f i = f' i) :
    (List.ofFn f).take j = (List.ofFn f').take j := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_take, List.length_ofFn] at h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    exact h ⟨i, lt_of_lt_of_le h1 (min_le_right _ _)⟩ (lt_of_lt_of_le h1 (min_le_left _ _))

theorem pconj_pcomm (a b s : G) : pconj (pcomm a b) s = pcomm (pconj a s) (pconj b s) := by
  simp [pconj, pcomm, mul_assoc]

theorem tau_congr_zc {L : ℕ} (u z z' : Fin L → G) (j : Fin L)
    (h : ∀ l : Fin L, l.val < j.val → pcomm (u l) (z l) = pcomm (u l) (z' l)) :
    tau u z j = tau u z' j := by
  unfold tau
  rw [take_ofFn_congr _ (fun l => pcomm (u l) (z' l)) j h]

theorem eq_of_dirElt_eq {L : ℕ} (u z : Fin L → G) (b b' : Fin L → G)
    (h : ∀ j, dirElt u (fun j => z j * b j) j = dirElt u (fun j => z j * b' j) j) : b = b' := by
  have key : ∀ n : ℕ, ∀ j : Fin L, j.val = n → b j = b' j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      have ht : tau u (fun j => z j * b j) j = tau u (fun j => z j * b' j) j := by
        apply tau_congr_zc
        intro l hl
        have := ih l.val (by omega) l rfl
        simp [this]
      have := h j
      unfold dirElt at this
      rw [ht] at this
      simpa [pconj] using this
  funext j
  exact key j.val j rfl

theorem dirElt_inv_mul_mem {N : Subgroup G} [N.Normal] {L : ℕ} (u z : Fin L → G)
    (b : Fin L → G) (hb : ∀ j, b j ∈ N) (j : Fin L) :
    (dirElt u z j)⁻¹ * dirElt u (fun j => z j * b j) j ∈ N := by
  rw [← QuotientGroup.eq (s := N)]
  have h1 := dirElt_map (QuotientGroup.mk' N) u z j
  have h2 := dirElt_map (QuotientGroup.mk' N) u (fun j => z j * b j) j
  have h3 : (QuotientGroup.mk' N) ∘ (fun j => z j * b j) = (QuotientGroup.mk' N) ∘ z := by
    funext i
    simp [(QuotientGroup.eq_one_iff (b i)).2 (hb i)]
  rw [h3] at h2
  exact (h2.trans h1.symm).symm

theorem card_bad_le [Finite G] {d L : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) {N Z : Subgroup G} [N.Normal] [Z.Normal]
    (hN : IsQMN N) (hZ : IsZOf N Z) (hN'Z : ⁅N, N⁆ ≤ Z) (u z : Fin L → G)
    (hgen : Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤) :
    Nat.card {b : Fin L → N //
        Subgroup.closure (Set.range (dirElt u fun j => z j * (b j : G))) ≠ ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ d * Nat.card Z ^ L := by
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    rcases lt_or_eq_of_le hMN with h | h
    · exact Or.inl (le_antisymm (hZ.2.2 M hM h) hZM)
    · exact Or.inr h
  refine le_trans ?_ (card_nongen_lifts_le g hg N Z hZ.2.1.le (IsZOf.le_frattini hN hZ)
    hN'Z hmin (dirElt u z) hgen)
  let n : (Fin L → N) → (Fin L → N) := fun b j =>
    ⟨(dirElt u z j)⁻¹ * dirElt u (fun j => z j * (b j : G)) j,
      dirElt_inv_mul_mem u z (fun j => (b j : G)) (fun j => (b j).2) j⟩
  have hn : ∀ b j, dirElt u z j * (n b j : G) = dirElt u (fun j => z j * (b j : G)) j := by
    intro b j; simp [n]
  refine Nat.card_le_card_of_injective
    (fun b => ⟨n b.1, ?_⟩) ?_
  · have : (Set.range fun j => dirElt u z j * (n b.1 j : G)) =
        Set.range (dirElt u fun j => z j * (b.1 j : G)) := by
      congr 1; funext j; exact hn _ j
    rw [this]; exact b.2
  · intro b b' hbb
    have h1 : n b.1 = n b'.1 := congrArg (fun x => x.1) hbb
    have h2 : ∀ j, dirElt u (fun j => z j * (b.1 j : G)) j =
        dirElt u (fun j => z j * (b'.1 j : G)) j := by
      intro j
      rw [← hn b.1 j, ← hn b'.1 j, h1]
    have := eq_of_dirElt_eq u z (fun j => (b.1 j : G)) (fun j => (b'.1 j : G)) h2
    apply Subtype.ext
    funext j
    exact Subtype.ext (congrFun this j)

/-- The tail products `s_j = ∏_{l>j} [u_l, z_l]`. -/
@[expose] def sTail {L : ℕ} (u z : Fin L → G) (j : Fin L) : G :=
  ((List.ofFn fun l => pcomm (u l) (z l)).drop (j + 1)).prod

/-- `ξ_j = (u_j^{z_j})^{s_j}`. -/
@[expose] def xiOf {L : ℕ} (u z : Fin L → G) (j : Fin L) : G :=
  pconj (pconj (u j) (z j)) (sTail u z j)

theorem card_pmap_le_sol [Finite G] {N : Subgroup G} [N.Normal] {L : ℕ} (u z : Fin L → G) :
    Nat.card {β : Fin L → N // pmap N (xiOf u z) β = 1} ≤
      Nat.card {b : Fin L → N // mainProd u (fun j => z j * (b j : G)) = mainProd u z} := by
  let c : (Fin L → N) → (Fin L → N) := fun β j =>
    ⟨sTail u z j * (β j : G) * (sTail u z j)⁻¹, (inferInstance : N.Normal).conj_mem _ (β j).2 _⟩
  refine Nat.card_le_card_of_injective (fun β => ⟨c β.1, ?_⟩) ?_
  · have h := mainProd_mul_right u z (fun j => (c β.1 j : G))
    have hβ : (pmap N (xiOf u z) β.1 : G) = 1 := by rw [β.2]; rfl
    rw [coe_pmap] at hβ
    have : (prodFin fun j => pconj (pcomm (pconj (u j) (z j)) (c β.1 j : G)) (sTail u z j)) = 1 := by
      rw [← hβ]
      congr 1
      funext j
      simp only [xiOf, pconj_pcomm]
      congr 1
      simp [pconj, c, mul_assoc]
    unfold sTail at this
    rw [h]
    rw [this, mul_one]
  · intro β β' h
    apply Subtype.ext
    funext j
    have := congrFun (congrArg Subtype.val h) j
    have h2 := congrArg Subtype.val this
    simp only [c] at h2
    exact Subtype.ext (by simpa using h2)

theorem card_quot_ge_two [Finite G] {N Z : Subgroup G} [N.Normal] [Z.Normal] (hZ : IsZOf N Z) :
    2 ≤ Nat.card (N ⧸ Z.subgroupOf N) := by
  have hlt : Z.subgroupOf N < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : N ≤ Z := by
      intro x hx
      have : (⟨x, hx⟩ : N) ∈ Z.subgroupOf N := by rw [h]; trivial
      exact this
    exact absurd hZ.2.1 (not_lt_of_ge this)
  have h1 : (Z.subgroupOf N).index ≠ 1 := fun h => hlt.ne (Subgroup.index_eq_one.1 h)
  have h2 : 0 < (Z.subgroupOf N).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  rw [← Subgroup.index_eq_card]
  omega

theorem card_N_pow [Finite G] {N Z : Subgroup G} [N.Normal] [Z.Normal] (hZ : IsZOf N Z) (L : ℕ) :
    Nat.card (Fin L → N) = Nat.card (N ⧸ Z.subgroupOf N) ^ L * Nat.card Z ^ L := by
  have h1 : Nat.card N = Nat.card (N ⧸ Z.subgroupOf N) * Nat.card Z := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf N)]
    congr 1
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ.2.1.le).toEquiv
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin L), Fintype.card_fin, h1, mul_pow]

/-- **Zero-change lift** (assembled from `sol_card` and `card_bad_le`). -/
theorem zeroChange_aux (d : ℕ) : ∃ c : ℕ, ∀ (L : ℕ), c ≤ L →
    ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (N Z : Subgroup G), IsQMN N → IsZOf N Z → ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ ≠ ⊥ →
    ⁅N, N⁆ ≤ Z → ∀ (u z : Fin L → G),
    Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤ →
    ∃ b : Fin L → N, mainProd u (fun j => z j * b j) = mainProd u z ∧
      Subgroup.closure (Set.range (dirElt u fun j => z j * b j)) = ⊤ := by
  refine ⟨2 * d + 3, fun L hL G _ _ g hg N Z hN hZ hZc _ hN'Z u z hgen => ?_⟩
  haveI : N.Normal := hN.1
  haveI : Z.Normal := hZ.1
  have h1 := sol_card g hg hN hZ hZc hN'Z (xiOf u z)
  have h2 := card_pmap_le_sol (N := N) u z
  have h3 := card_bad_le g hg hN hZ hN'Z u z hgen
  have hM := card_quot_ge_two hZ
  by_contra hcon
  have h4 : Nat.card {b : Fin L → N // mainProd u (fun j => z j * (b j : G)) = mainProd u z} ≤
      Nat.card {b : Fin L → N //
        Subgroup.closure (Set.range (dirElt u fun j => z j * (b j : G))) ≠ ⊤} := by
    refine Nat.card_le_card_of_injective
      (fun b => ⟨b.1, fun h => hcon ⟨b.1, b.2, h⟩⟩) ?_
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext this
  rw [card_N_pow hZ] at h1
  set m := Nat.card (N ⧸ Z.subgroupOf N)
  set zz := Nat.card Z
  have hz : 0 < zz ^ L := by
    apply pow_pos; exact Nat.card_pos
  have h5 : m ^ L * zz ^ L ≤ m ^ (2 * d + 2) * zz ^ L := by
    calc m ^ L * zz ^ L ≤ m ^ (d + 2) * Nat.card {β : Fin L → N // pmap N (xiOf u z) β = 1} := h1
      _ ≤ m ^ (d + 2) * (m ^ d * zz ^ L) :=
          Nat.mul_le_mul_left _ (h2.trans (h4.trans h3))
      _ = m ^ (2 * d + 2) * zz ^ L := by ring
  have h6 : m ^ L ≤ m ^ (2 * d + 2) := Nat.le_of_mul_le_mul_right h5 hz
  have h7 : m ^ (2 * d + 2) < m ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end NikolovSegal.KeyThm
