module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.Gaschutz

/-! # Lifting generating tuples — nodes `kt-gaschutz`, `kt-complements` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- **Gaschütz's lemma**: if `G` is `L`-generated, every `L`-tuple generating `G` modulo a normal
subgroup `N` lifts (by right multiplication with elements of `N`) to a generating tuple. -/
theorem gaschutz [Finite G] {L : ℕ} (N : Subgroup G) [N.Normal]
    (hgen : ∃ g : Fin L → G, Subgroup.closure (Set.range g) = ⊤) (y : Fin L → G)
    (hy : Subgroup.closure (Set.range y) ⊔ N = ⊤) :
    ∃ b : Fin L → N, Subgroup.closure (Set.range fun j => y j * b j) = ⊤ := by
  obtain ⟨g, hg⟩ := hgen
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hyq : Subgroup.closure (Set.range fun j => QuotientGroup.mk' N (y j)) = ⊤ := by
    have h1 : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure (Set.range y) ⊔ N) = ⊤ := by
      rw [hy, ← MonoidHom.range_eq_map]; exact MonoidHom.range_eq_top.2 hsurj
    have h2 : Subgroup.map (QuotientGroup.mk' N) N = ⊥ :=
      (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' N).ge
    rw [Subgroup.map_sup, h2, sup_bot_eq] at h1
    rwa [MonoidHom.map_closure, ← Set.range_comp] at h1
  obtain ⟨x, hx, hx2⟩ := MonoidHom.exists_comp_eq_and_closure_range_eq_top_of_surjective
    (QuotientGroup.mk' N) hsurj hg hyq
  refine ⟨fun j => ⟨(y j)⁻¹ * x j, ?_⟩, ?_⟩
  · have := congrFun hx j
    simp only [Function.comp, QuotientGroup.mk'_apply] at this
    exact (QuotientGroup.eq.1 this.symm)
  · simpa using hx2

/-- Number of complements of `N/Z` in `G/Z`, counted through the classes of the `N`-parts of a
generating tuple. -/
theorem card_complements_le [Finite G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N Z : Subgroup G) [N.Normal] [Z.Normal] :
    Nat.card {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ d := by
  have hex : ∀ (K : {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤}) i,
      ∃ n : N, ∃ k ∈ K.1, g i = k * n := by
    intro K i
    have h : g i ∈ K.1 ⊔ N := by rw [K.2.2.2]; trivial
    obtain ⟨k, hk, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.mp h
    exact ⟨⟨n, hn⟩, k, hk, h.symm⟩
  choose n k hk hgk using hex
  have key : ∀ K K' : {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤},
      (∀ i, (QuotientGroup.mk (n K i) : N ⧸ Z.subgroupOf N) = QuotientGroup.mk (n K' i)) →
      K.1 ≤ K'.1 := by
    intro K K' h
    have hz : ∀ i, (n K' i : G) * (n K i : G)⁻¹ ∈ Z := by
      intro i
      have h1 := QuotientGroup.eq.mp (h i)
      rw [Subgroup.mem_subgroupOf] at h1
      have h2 := Subgroup.Normal.conj_mem ‹Z.Normal› _ h1 (n K i : G)
      simpa [mul_assoc] using h2
    have hkK' : ∀ i, k K i ∈ K'.1 := by
      intro i
      have e : k K i = k K' i * ((n K' i : G) * (n K i : G)⁻¹) := by
        have a := hgk K i
        have b := hgk K' i
        have : k K i = g i * (n K i : G)⁻¹ := by rw [a]; simp
        rw [this, b]; simp [mul_assoc]
      rw [e]
      exact K'.1.mul_mem (hk K' i) (K'.2.1 (hz i))
    set S := Subgroup.closure (Set.range fun i => k K i) with hS
    have hSK : S ≤ K.1 := (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hk K i)
    have hSK' : S ≤ K'.1 := (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hkK' i)
    have hSN : S ⊔ N = ⊤ := by
      rw [eq_top_iff, ← hg, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [hgk K i]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
        (Subgroup.mem_sup_right (n K i).2)
    intro x hx
    have hx' : x ∈ S ⊔ N := by rw [hSN]; trivial
    obtain ⟨s, hs, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
    have hm' : m ∈ K.1 ⊓ N := ⟨by simpa using K.1.mul_mem (K.1.inv_mem (hSK hs)) hx, hm⟩
    rw [K.2.2.1] at hm'
    exact K'.1.mul_mem (hSK' hs) (K'.2.1 hm')
  have inj : Function.Injective
      (fun K : {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤} =>
        fun i => (QuotientGroup.mk (n K i) : N ⧸ Z.subgroupOf N)) := by
    intro K K' h
    have h' := congrFun h
    exact Subtype.ext (le_antisymm (key K K' h') (key K' K fun i => (h' i).symm))
  have := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at this

/-- Few non-generating lifts through an abelian chief factor `N/Z` with `Z ≤ Φ(G)`: they come from
complements of `N/Z` in `G/Z`, so there are at most `|N/Z|^d · |Z|^L` of them. -/
theorem card_nongen_lifts_le [Finite G] {d L : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (y : Fin L → G) (hy : Subgroup.closure (Set.range y) ⊔ N = ⊤) :
    Nat.card {b : Fin L → N // Subgroup.closure (Set.range fun j => y j * (b j : G)) ≠ ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ d * Nat.card Z ^ L := by
  classical
  set P := {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤} with hP
  -- the complement attached to a non-generating lift
  have hC : ∀ b : Fin L → N, Subgroup.closure (Set.range fun j => y j * (b j : G)) ≠ ⊤ →
      Z ≤ Subgroup.closure (Set.range fun j => y j * (b j : G)) ⊔ Z ∧
      (Subgroup.closure (Set.range fun j => y j * (b j : G)) ⊔ Z) ⊓ N = Z ∧
      (Subgroup.closure (Set.range fun j => y j * (b j : G)) ⊔ Z) ⊔ N = ⊤ := by
    intro b hb
    set H := Subgroup.closure (Set.range fun j => y j * (b j : G)) with hH
    set K := H ⊔ Z with hK
    have hKN : K ⊔ N = ⊤ := by
      rw [eq_top_iff, ← hy, sup_le_iff, Subgroup.closure_le]
      refine ⟨?_, le_sup_right⟩
      rintro _ ⟨j, rfl⟩
      have h1 : y j * (b j : G) ∈ K := Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩)
      have h2 : y j = (y j * (b j : G)) * ((b j : G))⁻¹ := by simp
      rw [SetLike.mem_coe, h2]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right (N.inv_mem (b j).2))
    have hKtop : K ≠ ⊤ := by
      intro h
      apply hb
      apply frattini_nongenerating
      rw [eq_top_iff, ← h]
      exact sup_le_sup_left hZΦ _
    have hZK : Z ≤ K := le_sup_right
    have hnorm : (K ⊓ N).Normal := by
      constructor
      intro t ht g
      have hg' : g ∈ K ⊔ N := by rw [hKN]; trivial
      obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg'
      have hc : n * t * n⁻¹ * t⁻¹ ∈ Z := hNab (Subgroup.commutator_mem_commutator hn ht.2)
      have h3 : n * t * n⁻¹ ∈ K ⊓ N := by
        have := Subgroup.mul_mem _ (le_inf hZK hZN hc) ht
        simpa [mul_assoc] using this
      have e : k * n * t * (k * n)⁻¹ = k * (n * t * n⁻¹) * k⁻¹ := by group
      rw [e]
      exact ⟨K.mul_mem (K.mul_mem hk h3.1) (K.inv_mem hk), ‹N.Normal›.conj_mem _ h3.2 k⟩
    have hK2 : K ⊓ N = Z := by
      rcases hmin (K ⊓ N) hnorm (le_inf hZK hZN) inf_le_right with h | h
      · exact h
      · exfalso
        apply hKtop
        rw [← hKN]
        exact (sup_eq_left.mpr (inf_eq_right.mp h)).symm
    exact ⟨hZK, hK2, hKN⟩
  obtain ⟨Kof, hKof⟩ : ∃ Kof : {b : Fin L → N // Subgroup.closure
      (Set.range fun j => y j * (b j : G)) ≠ ⊤} → P, ∀ b, (Kof b).1 =
        Subgroup.closure (Set.range fun j => y j * (b.1 j : G)) ⊔ Z :=
    ⟨fun b => ⟨_, hC b.1 b.2⟩, fun _ => rfl⟩
  let Q : P → Prop := fun K => ∃ b' : Fin L → N, ∀ j, y j * (b' j : G) ∈ K.1
  let b0 : P → Fin L → N := fun K => if h : Q K then h.choose else fun _ => 1
  have hb0 : ∀ K, Q K → ∀ j, y j * (b0 K j : G) ∈ K.1 := by
    intro K h
    simp only [b0, dif_pos h]
    exact h.choose_spec
  have hQ : ∀ b, Q (Kof b) := by
    intro b
    refine ⟨b.1, fun j => ?_⟩
    rw [hKof]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩)
  have hmem : ∀ b j, ((b0 (Kof b) j : G))⁻¹ * (b.1 j : G) ∈ Z := by
    intro b j
    have h1 := hb0 _ (hQ b) j
    have h2 : y j * (b.1 j : G) ∈ (Kof b).1 := by
      rw [hKof]
      exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩)
    have h3 : ((b0 (Kof b) j : G))⁻¹ * (b.1 j : G) ∈ (Kof b).1 ⊓ N := by
      refine ⟨?_, N.mul_mem (N.inv_mem (b0 (Kof b) j).2) (b.1 j).2⟩
      have := (Kof b).1.mul_mem ((Kof b).1.inv_mem h1) h2
      simpa [mul_assoc] using this
    rwa [(Kof b).2.2.1] at h3
  have inj : Function.Injective
      (fun b => (Kof b, fun j => (⟨_, hmem b j⟩ : Z)) :
        {b : Fin L → N // Subgroup.closure (Set.range fun j => y j * (b j : G)) ≠ ⊤} →
          P × (Fin L → Z)) := by
    intro b b' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have h4 := congrArg Subtype.val (congrFun h2 j)
    simp only at h4
    rw [h1] at h4
    exact mul_left_cancel h4
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin L), Fintype.card_fin] at this
  exact this.trans (Nat.mul_le_mul_right _ (card_complements_le g hg N Z))

end NikolovSegal.KeyThm
