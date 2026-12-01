module

public import LeanEval.Ore.Sporadic.HNK.Sem1

/-!
# HN chain: base regularity of `(0, 1, 3)` from the orbit sizes (abstract stabiliser-chain counting)
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

/-- the stabiliser in `H` of the point `b` -/
@[expose] def stb (H : Subgroup (Equiv.Perm X)) (b : X) : Subgroup (Equiv.Perm X) :=
  H ⊓ MulAction.stabilizer (Equiv.Perm X) b

theorem mem_stb {H : Subgroup (Equiv.Perm X)} {b : X} {g : Equiv.Perm X} :
    g ∈ stb H b ↔ g ∈ H ∧ g b = b := by
  simp [stb, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

theorem card_orbit_mul_card_stb (H : Subgroup (Equiv.Perm X)) (b : X) :
    Nat.card (MulAction.orbit H b) * Nat.card (stb H b) = Nat.card H := by
  have hos : Nat.card (MulAction.orbit H b) * Nat.card (MulAction.stabilizer H b) = Nat.card H := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm]
    exact Subgroup.card_mul_index _
  have hst : Nat.card (MulAction.stabilizer H b) = Nat.card (stb H b) := by
    refine Nat.card_congr
      { toFun := fun g => (⟨g.1.1, mem_stb.2 ⟨g.1.2, by
          have := g.2
          rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def] at this
          exact this⟩⟩ : stb H b)
        invFun := fun g => (⟨⟨g.1, (mem_stb.1 g.2).1⟩, by
          rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
          exact (mem_stb.1 g.2).2⟩ : MulAction.stabilizer H b)
        left_inv := fun g => rfl
        right_inv := fun g => rfl }
  rw [← hst]; exact hos

theorem mem_orbit_of_mem {H : Subgroup (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ H) (b : X) :
    g b ∈ MulAction.orbit H b :=
  ⟨⟨g, hg⟩, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩

theorem card_orbit_ge (H : Subgroup (Equiv.Perm X)) (b : X) (n : ℕ) (P : ℕ → X)
    (hP : ∀ j < n, ∃ g ∈ H, g b = P j) (hinj : ∀ i < n, ∀ j < n, P i = P j → i = j) :
    ((Finset.range n).image P : Set X) ⊆ MulAction.orbit H b ∧
    n ≤ Nat.card (MulAction.orbit H b) := by
  have hsub : ((Finset.range n).image P : Set X) ⊆ MulAction.orbit H b := by
    intro y hy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨g, hg, hgb⟩ := hP j hj
    rw [← hgb]; exact mem_orbit_of_mem hg b
  refine ⟨hsub, ?_⟩
  have hc : ((Finset.range n).image P).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hinj i (by simpa using hi) j (by simpa using hj) h
  calc n = ((Finset.range n).image P : Set X).ncard := by rw [Set.ncard_coe_finset, hc]
    _ ≤ (MulAction.orbit H b).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = _ := Nat.card_coe_set_eq _ |>.symm

/-- abstract regularity: a group `H` with a point chain `b0, b1, b2` such that the stabiliser of `b0`
has order `n1 * n2`, and orbit lower bounds of size `n1`, `n2` on `b1`, `b2` -/
theorem chain_regular (H : Subgroup (Equiv.Perm X)) (b0 b1 b2 : X) (n1 n2 : ℕ)
    (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hc0 : Nat.card (stb H b0) = n1 * n2)
    (P1 P2 : ℕ → X)
    (h1 : ∀ j < n1, ∃ g ∈ stb H b0, g b1 = P1 j) (i1 : ∀ i < n1, ∀ j < n1, P1 i = P1 j → i = j)
    (h2 : ∀ j < n2, ∃ g ∈ stb (stb H b0) b1, g b2 = P2 j)
    (i2 : ∀ i < n2, ∀ j < n2, P2 i = P2 j → i = j) :
    (∀ g ∈ stb (stb (stb H b0) b1) b2, g = 1) ∧
    (∀ g ∈ stb H b0, ∃ j < n1, g b1 = P1 j) ∧
    (∀ g ∈ stb (stb H b0) b1, ∃ j < n2, g b2 = P2 j) := by
  obtain ⟨s1, o1⟩ := card_orbit_ge (stb H b0) b1 n1 P1 h1 i1
  obtain ⟨s2, o2⟩ := card_orbit_ge (stb (stb H b0) b1) b2 n2 P2 h2 i2
  have e1 := card_orbit_mul_card_stb (stb H b0) b1
  have e2 := card_orbit_mul_card_stb (stb (stb H b0) b1) b2
  have hpos : 0 < Nat.card (stb (stb (stb H b0) b1) b2) := Nat.card_pos
  set a := Nat.card (MulAction.orbit (stb H b0) b1)
  set b := Nat.card (MulAction.orbit (stb (stb H b0) b1) b2)
  set c := Nat.card (stb (stb (stb H b0) b1) b2)
  have hprod : a * (b * c) = n1 * n2 := by rw [e2, e1, hc0]
  have ha : a = n1 ∧ b = n2 ∧ c = 1 := by
    have h12 : n1 * n2 ≤ a * b := Nat.mul_le_mul o1 o2
    have : a * b * c = n1 * n2 := by rw [← hprod]; ring
    have hc1 : c = 1 := by
      by_contra hne
      have : 2 ≤ c := by omega
      have : a * b * 2 ≤ a * b * c := Nat.mul_le_mul_left _ this
      have hn : 0 < n1 * n2 := Nat.mul_pos hn1 hn2
      omega
    rw [hc1] at this
    have hab : a * b = n1 * n2 := by simpa using this
    have hae : a = n1 := by
      by_contra hne
      have : n1 + 1 ≤ a := by omega
      have := Nat.mul_le_mul this o2
      nlinarith
    refine ⟨hae, ?_, hc1⟩
    rw [hae] at hab
    exact Nat.eq_of_mul_eq_mul_left hn1 hab
  obtain ⟨hae, hbe, hce⟩ := ha
  have hfin : ∀ (S : Set X) (T : Set X), S ⊆ T → T.ncard ≤ S.ncard → S = T := by
    intro S T hST hle
    exact Set.eq_of_subset_of_ncard_le hST hle (Set.toFinite _)
  have q1 : ((Finset.range n1).image P1 : Set X) = MulAction.orbit (stb H b0) b1 := by
    refine hfin _ _ s1 ?_
    have hao : (MulAction.orbit (stb H b0) b1).ncard = n1 := by rw [← Nat.card_coe_set_eq]; exact hae
    rw [hao, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact i1 i (by simpa using hi) j (by simpa using hj) h
  have q2 : ((Finset.range n2).image P2 : Set X) = MulAction.orbit (stb (stb H b0) b1) b2 := by
    refine hfin _ _ s2 ?_
    have hbo : (MulAction.orbit (stb (stb H b0) b1) b2).ncard = n2 := by rw [← Nat.card_coe_set_eq]; exact hbe
    rw [hbo, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact i2 i (by simpa using hi) j (by simpa using hj) h
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    have hu : Nat.card (stb (stb (stb H b0) b1) b2) = 1 := hce
    rw [Nat.card_eq_one_iff_unique] at hu
    obtain ⟨hsub, _⟩ := hu
    have := hsub.elim ⟨g, hg⟩ 1
    exact congrArg Subtype.val this
  · intro g hg
    have : g b1 ∈ MulAction.orbit (stb H b0) b1 := mem_orbit_of_mem hg b1
    rw [← q1] at this
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at this
    obtain ⟨j, hj, hjg⟩ := this
    exact ⟨j, hj, hjg.symm⟩
  · intro g hg
    have : g b2 ∈ MulAction.orbit (stb (stb H b0) b1) b2 := mem_orbit_of_mem hg b2
    rw [← q2] at this
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at this
    obtain ⟨j, hj, hjg⟩ := this
    exact ⟨j, hj, hjg.symm⟩

theorem card_stb_x0 : Nat.card (stb PH x0) = 239500800 := by
  have h : stb PH x0 = (PH ⊓ fixingSubgroup (Equiv.Perm X) {x0} : Subgroup _) := by
    ext g
    rw [mem_stb, Subgroup.mem_inf, mem_fixingSubgroup_iff]
    simp
  rw [h]; exact card_PH_stab_zero

end CFSG.LeanEval.Ore.HNK
