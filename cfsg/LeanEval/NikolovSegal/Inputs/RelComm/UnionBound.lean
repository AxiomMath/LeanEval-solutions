module

public import LeanEval.NikolovSegal.Defs
public import Mathlib.Order.Atoms
public import Mathlib.Tactic.Group
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Union bound over maximal supplements; NS07 Lemma `v(M,y)` (node `rc-unionbound`)

(1) If `⟨W^a⟩ ≠ G` (with `⟨W⟩ N = G`, `N ⊴ G`) then `⟨W^a⟩ ≤ M` for a maximal subgroup `M` with
`M ⊔ N = ⊤` (`⟨W^a⟩ N = G` since `w^a ≡ w` mod `N`); hence
`#bad ≤ Σ_{M max, M ⊔ N = ⊤} ∏_j #{a ∈ N | a⁻¹ w_j a ∈ M}`.
(2) NS07 Lemma `v(M,y)`: if `b⁻¹ y b ∈ M` (`b ∈ N`) then
`#{a ∈ N | a⁻¹ y a ∈ M} = |C_N(y)| · |{n⁻¹ y'⁻¹ n y' | n ∈ N} ∩ (M ⊓ N)|` with `y' = b⁻¹ y b`
(`y^a ∈ M ⟺ [y', b⁻¹a] ∈ M ∩ [y',N]`, fibres of `c ↦ [y',c]` are cosets of `C_N(y')`).
Conventions: `[p,q] = p⁻¹ q⁻¹ p q`, `y^a = a⁻¹ y a`. -/

public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] [Finite G]

theorem gen_mod_pert' {ι : Type*} (N : Subgroup G) [N.Normal] (E E' : ι → G)
    (h : ∀ j, (E j)⁻¹ * E' j ∈ N) :
    Subgroup.closure (Set.range E') ⊔ N = Subgroup.closure (Set.range E) ⊔ N := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have : E' j = E j * ((E j)⁻¹ * E' j) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
      (Subgroup.mem_sup_right (h j))
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have : E j = E' j * ((E j)⁻¹ * E' j)⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right (h j)))

theorem card_nongen_le_sum (N : Subgroup G) [N.Normal] {L : ℕ} (w : Fin L → G)
    (hw : Subgroup.closure (Set.range w) ⊔ N = ⊤) :
    Nat.card {a : Fin L → N //
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) ≠ ⊤} ≤
      ∑ᶠ (M : Subgroup G) (_ : IsCoatom M ∧ M ⊔ N = ⊤),
        ∏ j, Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
      SetLike.coe_injective
  haveI : Fintype (Subgroup G) := Fintype.ofFinite _
  set Mset : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ M ⊔ N = ⊤) with hMset
  have hsupp : (Function.support fun M : Subgroup G => ∑ᶠ (_ : IsCoatom M ∧ M ⊔ N = ⊤),
      ∏ j, Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M}) ⊆ (Mset : Set (Subgroup G)) := by
    intro M hM
    by_contra hnot
    apply hM
    have : ¬ (IsCoatom M ∧ M ⊔ N = ⊤) := by simpa [hMset] using hnot
    simp [finsum_eq_if, this]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum : ∀ M ∈ Mset, (∑ᶠ (_ : IsCoatom M ∧ M ⊔ N = ⊤),
      ∏ j, Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M}) =
      ∏ j, Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} := by
    intro M hM
    have : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hMset] using hM
    simp [finsum_eq_if, this]
  rw [Finset.sum_congr rfl hsum]
  have hcard : ∀ M : Subgroup G,
      Nat.card {a : Fin L → N // ∀ j, ((a j : G))⁻¹ * w j * (a j : G) ∈ M} =
      ∏ j, Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} := by
    intro M
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun j (a : N) =>
      ((a : G))⁻¹ * w j * (a : G) ∈ M)), Nat.card_pi]
  calc Nat.card {a : Fin L → N //
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) ≠ ⊤}
      = (Finset.univ.filter (fun a : Fin L → N =>
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) ≠ ⊤)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ (Mset.biUnion (fun M => Finset.univ.filter (fun a : Fin L → N =>
          ∀ j, ((a j : G))⁻¹ * w j * (a j : G) ∈ M))).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        set W := Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) with hW
        have hWN : W ⊔ N = ⊤ := by
          rw [hW, gen_mod_pert' N w, hw]
          intro j
          have h1 : (w j)⁻¹ * (((a j : G))⁻¹ * w j * (a j : G)) =
              ((w j)⁻¹ * ((a j : G))⁻¹ * w j) * (a j : G) := by group
          rw [h1]
          exact N.mul_mem (by
            simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _
              (N.inv_mem (a j).2) (w j)⁻¹) (a j).2
        obtain ⟨M, hM, hWM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom W).resolve_left ha
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hMset]
        refine ⟨M, ⟨hM, ?_⟩, fun j => hWM (Subgroup.subset_closure ⟨j, rfl⟩)⟩
        exact eq_top_iff.2 (hWN.ge.trans (sup_le_sup_right hWM _))
    _ ≤ ∑ M ∈ Mset, (Finset.univ.filter (fun a : Fin L → N =>
          ∀ j, ((a j : G))⁻¹ * w j * (a j : G) ∈ M)).card := Finset.card_biUnion_le
    _ = _ := by
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_fiber_aux (N M : Subgroup G) (y' : G) :
    Nat.card {c : N // ((c : G))⁻¹ * y'⁻¹ * (c : G) * y' ∈ M} =
      Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} := by
  classical
  rw [mul_comm, ← Nat.card_prod]
  let f : N → G := fun c => ((c : G))⁻¹ * y'⁻¹ * (c : G) * y'
  have hex : ∀ v : G, ∃ c : N, (∃ n : N, v = f n) → f c = v := by
    intro v
    by_cases h : ∃ n : N, v = f n
    · obtain ⟨n, hn⟩ := h; exact ⟨n, fun _ => hn.symm⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose g hg using hex
  have key : ∀ (d c0 : N), (d : G) * y' = y' * d → f (d * c0) = f c0 := by
    intro d c0 hd
    have : y'⁻¹ * (d : G) = d * y'⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hd]; group
    simp only [f, Subgroup.coe_mul, mul_inv_rev]
    calc _ = ((c0 : G))⁻¹ * ((d : G)⁻¹ * (y'⁻¹ * (d : G))) * (c0 : G) * y' := by group
      _ = _ := by rw [this]; group
  have hgf : ∀ c : N, f (g (f c)) = f c := fun c => hg (f c) ⟨c, rfl⟩
  refine Nat.card_congr
    { toFun := fun c => (⟨⟨f c.1, ⟨c.1, rfl⟩, c.2⟩, ⟨c.1 * (g (f c.1))⁻¹, ?_⟩⟩)
      invFun := fun p => ⟨p.2.1 * g p.1.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := hgf c.1
    simp only [f] at h
    have h2 := mul_right_cancel h
    set a : G := ((c.1 : N) : G)
    set b : G := ((g (f c.1) : N) : G)
    have h3 : a * b⁻¹ * y'⁻¹ = y'⁻¹ * (a * b⁻¹) := by
      calc a * b⁻¹ * y'⁻¹ = a * (b⁻¹ * y'⁻¹ * b) * b⁻¹ := by group
        _ = a * (a⁻¹ * y'⁻¹ * a) * b⁻¹ := by rw [h2]
        _ = _ := by group
    have h4 : a * b⁻¹ * y' = y' * (a * b⁻¹) := by
      calc a * b⁻¹ * y' = y' * (y'⁻¹ * (a * b⁻¹)) * y' := by group
        _ = y' * (a * b⁻¹ * y'⁻¹) * y' := by rw [← h3]
        _ = _ := by group
    exact h4
  · obtain ⟨⟨v, hv1, hv2⟩, d, hd⟩ := p
    have hf : f (d * g v) = v := (key d (g v) hd).trans (hg v hv1)
    show f (d * g v) ∈ M
    rw [hf]; exact hv2
  · rintro ⟨c, hc⟩
    apply Subtype.ext
    show (c * (g (f c))⁻¹) * g (f c) = c
    simp
  · rintro ⟨⟨v, hv1, hv2⟩, d, hd⟩
    have hf : f (d * g v) = v := (key d (g v) hd).trans (hg v hv1)
    apply Prod.ext
    · apply Subtype.ext
      exact hf
    · apply Subtype.ext
      apply Subtype.ext
      show (((d * g v) * (g (f (d * g v)))⁻¹ : N) : G) = (d : G)
      rw [hf]; simp

theorem card_conj_mem_eq (N M : Subgroup G) [N.Normal] (y : G) (b : N)
    (hb : ((b : G))⁻¹ * y * (b : G) ∈ M) :
    Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} =
      Nat.card {c : N // (c : G) * y = y * (c : G)} *
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * ((b : G)⁻¹ * y * b)⁻¹ * (n : G) *
          ((b : G)⁻¹ * y * b)) ∧ z ∈ M} := by
  set y' : G := (b : G)⁻¹ * y * (b : G) with hy'
  -- shift `a = b * c`
  have h1 : Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} =
      Nat.card {c : N // ((c : G))⁻¹ * y'⁻¹ * (c : G) * y' ∈ M} := by
    refine Nat.card_congr
      (Equiv.subtypeEquiv (Equiv.mulLeft b⁻¹) fun a => ?_)
    have e : (((b⁻¹ * a : N) : G))⁻¹ * y'⁻¹ * ((b⁻¹ * a : N) : G) * y' =
        (((a : G))⁻¹ * y * (a : G))⁻¹ * y' := by
      simp only [hy', Subgroup.coe_mul, Subgroup.coe_inv]; group
    show _ ∈ M ↔ (((b⁻¹ * a : N) : G))⁻¹ * y'⁻¹ * ((b⁻¹ * a : N) : G) * y' ∈ M
    rw [e]
    constructor
    · intro h; exact M.mul_mem (M.inv_mem h) hb
    · intro h
      have := M.mul_mem h (M.inv_mem hb)
      have e2 : (((a : G))⁻¹ * y * (a : G))⁻¹ * y' * y'⁻¹ = (((a : G))⁻¹ * y * (a : G))⁻¹ :=
          by group
      rw [e2] at this
      simpa using M.inv_mem this
  have h2 : Nat.card {c : N // (c : G) * y = y * (c : G)} =
      Nat.card {c : N // (c : G) * y' = y' * (c : G)} := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      ⟨fun c => b⁻¹ * c * b, fun c => b * c * b⁻¹, fun c => by group, fun c => by group⟩
          fun c => ?_)
    have e1 : (((b⁻¹ * c * b : N) : G)) * y' = (b : G)⁻¹ * ((c : G) * y) * b := by
      simp only [hy', Subgroup.coe_mul, Subgroup.coe_inv]; group
    have e2 : y' * (((b⁻¹ * c * b : N) : G)) = (b : G)⁻¹ * (y * (c : G)) * b := by
      simp only [hy', Subgroup.coe_mul, Subgroup.coe_inv]; group
    show _ ↔ ((b⁻¹ * c * b : N) : G) * y' = y' * ((b⁻¹ * c * b : N) : G)
    rw [e1, e2]; simp
  rw [h1, h2, card_fiber_aux]

end NikolovSegal.RelComm
