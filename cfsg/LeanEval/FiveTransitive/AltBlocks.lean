module

public import LeanEval.FiveTransitive.AltTwoPart
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Data.Set.Card

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction Set
open scoped Pointwise

variable {m : ℕ}

private lemma ncard_inter_smul_left' {α β : Type*} [Group α] [MulAction α β] (u : α)
    (A B : Set β) : (A ∩ u • B).ncard = (u⁻¹ • A ∩ B).ncard := by
  have : A ∩ u • B = u • (u⁻¹ • A ∩ B) := by
    rw [Set.smul_set_inter, smul_inv_smul]
  rw [this, Set.ncard_smul_set]

/-- Block system lemma, case of at least three blocks. -/
private lemma blocks_three {K : Subgroup (Perm (Fin m))}
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K)
    (S : Set (Set (Fin m)))
    (hSK : ∀ u ∈ K, u • S = S)
    (hS1 : ∀ C ∈ S, ∀ D ∈ S, C = D ∨ Disjoint C D)
    (hS2 : ∀ C ∈ S, 2 ≤ C.ncard)
    (hS3 : 3 ≤ S.ncard) : False := by
  classical
  have key : ∀ g ∈ K, (S ∩ g • S).ncard = S.ncard := by
    intro g hg; rw [hSK g hg, Set.inter_self]
  have hinvL : ∀ (u g : Perm (Fin m)), u ∈ K → (S ∩ (u * g) • S).ncard = (S ∩ g • S).ncard := by
    intro u g hu
    rw [mul_smul, ncard_inter_smul_left']
    have : u⁻¹ • S = S := hSK u⁻¹ (K.inv_mem hu)
    rw [this]
  have hinvR : ∀ (u g : Perm (Fin m)), u ∈ K → (S ∩ (g * u) • S).ncard = (S ∩ g • S).ncard := by
    intro u g hu
    rw [mul_smul, hSK u hu]
  -- three distinct blocks
  obtain ⟨C0, C1, C2, h0, h1, h2, h01, h02, h12⟩ := (Set.two_lt_ncard_iff (Set.toFinite S)).mp
    (by omega)
  have two : ∀ C ∈ S, ∃ x y, x ∈ C ∧ y ∈ C ∧ x ≠ y := fun C hC =>
    (Set.one_lt_ncard_iff (Set.toFinite C)).mp (by have := hS2 C hC; omega)
  obtain ⟨u1, u2, hu1, hu2, hu12⟩ := two C0 h0
  obtain ⟨w, z1, hw, hz1, hwz1⟩ := two C1 h1
  obtain ⟨v, z2, hv, hz2, hvz2⟩ := two C2 h2
  have d01 := (hS1 C0 h0 C1 h1).resolve_left h01
  have d02 := (hS1 C0 h0 C2 h2).resolve_left h02
  have d12 := (hS1 C1 h1 C2 h2).resolve_left h12
  have n01 : ∀ x, x ∈ C0 → x ∉ C1 := fun x hx hx' => Set.disjoint_left.mp d01 hx hx'
  have n02 : ∀ x, x ∈ C0 → x ∉ C2 := fun x hx hx' => Set.disjoint_left.mp d02 hx hx'
  have n12 : ∀ x, x ∈ C1 → x ∉ C2 := fun x hx hx' => Set.disjoint_left.mp d12 hx hx'
  -- a block containing two points in different blocks is impossible
  have clash : ∀ D ∈ S, ∀ Ca ∈ S, ∀ Cb ∈ S, ∀ x y, x ∈ D → y ∈ D → x ∈ Ca → y ∈ Cb → Ca = Cb := by
    intro D hD Ca hCa Cb hCb x y hx hy hxa hyb
    have e1 : D = Ca := (hS1 D hD Ca hCa).resolve_right
      (Set.not_disjoint_iff.mpr ⟨x, hx, hxa⟩)
    have e2 : D = Cb := (hS1 D hD Cb hCb).resolve_right
      (Set.not_disjoint_iff.mpr ⟨y, hy, hyb⟩)
    rw [← e1, ← e2]
  -- distinctness of the points
  have huw : u1 ≠ w := fun h => n01 u1 hu1 (h ▸ hw)
  have hu2w : u2 ≠ w := fun h => n01 u2 hu2 (h ▸ hw)
  have huv : u1 ≠ v := fun h => n02 u1 hu1 (h ▸ hv)
  have hwv : w ≠ v := fun h => n12 w hw (h ▸ hv)
  have hz1u : z1 ≠ u1 := fun h => n01 u1 hu1 (h ▸ hz1)
  have hz1v : z1 ≠ v := fun h => n12 z1 hz1 (h ▸ hv)
  have hz2u : z2 ≠ u1 := fun h => n02 u1 hu1 (h ▸ hz2)
  have hz2w : z2 ≠ w := fun h => n12 w hw (h ▸ hz2)
  have hu2u1 : u2 ≠ u1 := hu12.symm
  -- the permutations
  let c₁ : Perm (Fin m) := swap u1 u2 * swap u2 w
  let c₂ : Perm (Fin m) := swap u1 w * swap w v
  have hc₁A : c₁ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [c₁, Perm.sign_mul, Perm.sign_swap hu12, Perm.sign_swap hu2w]
    decide
  have hc₂A : c₂ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [c₂, Perm.sign_mul, Perm.sign_swap huw, Perm.sign_swap hwv]
    decide
  have mem_inv : ∀ (c : Perm (Fin m)) (C : Set (Fin m)) (x : Fin m), x ∈ c⁻¹ • C ↔ c x ∈ C := by
    intro c C x
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; rfl
  have notin : ∀ (c : Perm (Fin m)) (C : Set (Fin m)), ∀ Ca ∈ S, ∀ Cb ∈ S, ∀ x y,
      c x ∈ C → c y ∈ C → x ∈ Ca → y ∈ Cb → Ca ≠ Cb → C ∉ c • S := by
    intro c C Ca hCa Cb hCb x y hx hy hxa hyb hne hmem
    have hD : c⁻¹ • C ∈ S := by
      have := (Set.mem_smul_set_iff_inv_smul_mem).mp hmem
      simpa using this
    exact hne (clash _ hD Ca hCa Cb hCb x y ((mem_inv _ _ _).mpr hx) ((mem_inv _ _ _).mpr hy)
      hxa hyb)
  -- evaluations
  have ne1 := Ne.symm huw
  have ne2 := Ne.symm hu2w
  have ne3 := Ne.symm huv
  have ne4 := Ne.symm hwv
  have ne5 := Ne.symm hz1u
  have ne6 := Ne.symm hz1v
  have ne7 := Ne.symm hz2u
  have ne8 := Ne.symm hz2w
  have ne9 := Ne.symm hu12
  have ne10 : u2 ≠ z1 := fun h => n01 u2 hu2 (h ▸ hz1)
  have ne11 : u2 ≠ v := fun h => n02 u2 hu2 (h ▸ hv)
  have ne12 : u2 ≠ z2 := fun h => n02 u2 hu2 (h ▸ hz2)
  have ne13 : z1 ≠ z2 := fun h => n12 z1 hz1 (h ▸ hz2)
  have ne14 : w ≠ z2 := hz2w.symm
  have ne15 : z1 ≠ u2 := Ne.symm ne10
  have ne16 : v ≠ u2 := Ne.symm ne11
  have ne17 : z2 ≠ u2 := Ne.symm ne12
  have ne18 : z2 ≠ z1 := Ne.symm ne13
  have ne19 : u1 ≠ z2 := Ne.symm hz2u
  have ne20 : w ≠ z1 := hwz1
  have ne21 : v ≠ z1 := Ne.symm hz1v
  have ne22 : z1 ≠ w := Ne.symm hwz1
  have ne23 : z2 ≠ v := Ne.symm hvz2
  have e11 : c₁ u1 = u2 := by simp [c₁, swap_apply_def, *]
  have e12 : c₁ u2 = w := by simp [c₁, swap_apply_def, *]
  have e13 : c₁ w = u1 := by simp [c₁, swap_apply_def, *]
  have e21 : c₂ u1 = w := by simp [c₂, swap_apply_def, *]
  have e22 : c₂ w = v := by simp [c₂, swap_apply_def, *]
  have e23 : c₂ v = u1 := by simp [c₂, swap_apply_def, *]
  have e2u : c₂ u2 = u2 := by simp [c₂, swap_apply_def, *]
  have e2z1 : c₂ z1 = z1 := by simp [c₂, swap_apply_def, *]
  have e2z2 : c₂ z2 = z2 := by simp [c₂, swap_apply_def, *]
  have fix₁ : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ w → c₁ x = x := by
    intro x h1 h2 h3; simp [c₁, swap_apply_def, *]
  have hC0c₁ : C0 ∉ c₁ • S :=
    notin c₁ C0 C0 h0 C1 h1 u1 w (by rw [e11]; exact hu2) (by rw [e13]; exact hu1) hu1 hw h01
  have hC0c₂ : C0 ∉ c₂ • S :=
    notin c₂ C0 C2 h2 C0 h0 v u2 (by rw [e23]; exact hu1) (by rw [e2u]; exact hu2) hv hu2
      (Ne.symm h02)
  have hC1c₂ : C1 ∉ c₂ • S :=
    notin c₂ C1 C0 h0 C1 h1 u1 z1 (by rw [e21]; exact hw) (by rw [e2z1]; exact hz1) hu1 hz1 h01
  have hC2c₂ : C2 ∉ c₂ • S :=
    notin c₂ C2 C1 h1 C2 h2 w z2 (by rw [e22]; exact hv) (by rw [e2z2]; exact hz2) hw hz2 h12
  have hn₁ : c₁ ∉ K := fun hc => hC0c₁ (by rw [hSK c₁ hc]; exact h0)
  have hn₂ : c₂ ∉ K := fun hc => hC0c₂ (by rw [hSK c₂ hc]; exact h0)
  -- fixing blocks
  have hfix : ∀ (c : Perm (Fin m)) (D : Set (Fin m)), (∀ x ∈ D, c x = x) → c • D = D := by
    intro c D hD
    have hsub : D ⊆ c • D := by
      intro x hx
      refine Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
      have : c⁻¹ x = x := by
        have := hD x hx
        rw [Perm.inv_eq_iff_eq]; exact this.symm
      simpa [Perm.smul_def, this] using hx
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set])
      (Set.toFinite _)).symm
  have hb1 : S \ {C0, C1} ⊆ S ∩ c₁ • S := by
    intro D hD
    simp only [mem_diff, mem_insert_iff, mem_singleton_iff, not_or] at hD
    obtain ⟨hDS, hD0, hD1⟩ := hD
    refine ⟨hDS, ?_⟩
    have d0 := (hS1 D hDS C0 h0).resolve_left hD0
    have d1 := (hS1 D hDS C1 h1).resolve_left hD1
    have hf : c₁ • D = D := by
      apply hfix
      intro x hx
      apply fix₁
      · intro h; exact Set.disjoint_left.mp d0 hx (h ▸ hu1)
      · intro h; exact Set.disjoint_left.mp d0 hx (h ▸ hu2)
      · intro h; exact Set.disjoint_left.mp d1 hx (h ▸ hw)
    have : c₁ • D ∈ c₁ • S := Set.smul_mem_smul_set hDS
    rwa [hf] at this
  have hb2 : S ∩ c₂ • S ⊆ S \ {C0, C1, C2} := by
    intro D hD
    refine ⟨hD.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact hC0c₂ hD.2
    · rintro rfl; exact hC1c₂ hD.2
    · rintro rfl; exact hC2c₂ hD.2
  have hsub2 : ({C0, C1} : Set (Set (Fin m))) ⊆ S := by
    intro x hx; rcases hx with rfl | rfl <;> assumption
  have hsub3 : ({C0, C1, C2} : Set (Set (Fin m))) ⊆ S := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hc2 : ({C0, C1} : Set (Set (Fin m))).ncard = 2 := Set.ncard_pair h01
  have hc3 : ({C0, C1, C2} : Set (Set (Fin m))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨C0, C1, C2, h01, h02, h12, rfl⟩
  have l1 : S.ncard - 2 ≤ (S ∩ c₁ • S).ncard := by
    have := Set.ncard_le_ncard hb1 (Set.toFinite _)
    rwa [Set.ncard_diff hsub2 (Set.toFinite _), hc2] at this
  have l2 : (S ∩ c₂ • S).ncard ≤ S.ncard - 3 := by
    have := Set.ncard_le_ncard hb2 (Set.toFinite _)
    rwa [Set.ncard_diff hsub3 (Set.toFinite _), hc3] at this
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := hDC c₁ hc₁A c₂ hc₂A hn₁ hn₂
  have : (S ∩ c₂ • S).ncard = (S ∩ c₁ • S).ncard := by
    rw [e, hinvR k₂ _ hk₂, hinvL k₁ _ hk₁]
  omega

/-- A transitive subgroup with `AltDC` has no non-trivial block. -/
theorem AltDC.blocks (hm : 12 ≤ m) {K : Subgroup (Perm (Fin m))}
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K) [IsPretransitive K (Fin m)]
    (B : Set (Fin m)) (hB : IsBlock K B) (hB2 : B.Nontrivial) (hBu : B ≠ Set.univ) : False := by
  classical
  have hB' : ∀ k ∈ K, k • B = B ∨ Disjoint (k • B) B := by
    intro k hk
    exact isBlock_iff_smul_eq_or_disjoint.mp hB ⟨k, hk⟩
  set S : Set (Set (Fin m)) := {C | ∃ k ∈ K, k • B = C} with hS
  have hSmem : ∀ C, C ∈ S ↔ ∃ k ∈ K, k • B = C := fun C => Iff.rfl
  have hSK : ∀ u ∈ K, u • S = S := by
    intro u hu
    ext C
    rw [Set.mem_smul_set_iff_inv_smul_mem, hSmem, hSmem]
    constructor
    · rintro ⟨k, hk, e⟩
      refine ⟨u * k, K.mul_mem hu hk, ?_⟩
      rw [mul_smul, e]; simp
    · rintro ⟨k, hk, e⟩
      refine ⟨u⁻¹ * k, K.mul_mem (K.inv_mem hu) hk, ?_⟩
      rw [mul_smul, e]
  have hS1 : ∀ C ∈ S, ∀ D ∈ S, C = D ∨ Disjoint C D := by
    rintro C ⟨k, hk, rfl⟩ D ⟨k', hk', rfl⟩
    rcases hB' (k'⁻¹ * k) (K.mul_mem (K.inv_mem hk') hk) with h | h
    · left
      rw [mul_smul] at h
      calc k • B = k' • (k'⁻¹ • k • B) := by simp
        _ = k' • B := by rw [h]
    · right
      rw [mul_smul] at h
      have := Set.disjoint_smul_set (a := k') |>.mpr h
      simpa using this
  have hsz : ∀ C ∈ S, C.ncard = B.ncard := by
    rintro C ⟨k, hk, rfl⟩; exact Set.ncard_smul_set _ _
  have ha : 2 ≤ B.ncard := by
    have := (Set.one_lt_ncard_iff (Set.toFinite B)).mpr
      (by obtain ⟨x, hx, y, hy, hxy⟩ := hB2; exact ⟨x, y, hx, hy, hxy⟩)
    omega
  have hSorb : S = MulAction.orbit K B := by
    ext C
    rw [hSmem, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, hk, e⟩; exact ⟨⟨k, hk⟩, e⟩
    · rintro ⟨k, e⟩; exact ⟨k, k.2, e⟩
  have hprod : B.ncard * S.ncard = m := by
    rw [hSorb, hB.ncard_block_mul_ncard_orbit_eq hB2.nonempty]
    simp
  have hBS : B ∈ S := ⟨1, K.one_mem, by simp⟩
  obtain ⟨p, hp⟩ : ∃ p, p ∉ B := by
    by_contra hcon
    push Not at hcon
    exact hBu (Set.eq_univ_of_forall hcon)
  obtain ⟨b0, hb0⟩ := hB2.nonempty
  obtain ⟨g, hg⟩ := exists_smul_eq K b0 p
  have hCS : (g : Perm (Fin m)) • B ∈ S := ⟨g, g.2, rfl⟩
  have hCne : (g : Perm (Fin m)) • B ≠ B := by
    intro h
    apply hp
    rw [← h]
    exact ⟨b0, hb0, hg⟩
  have hb2 : 2 ≤ S.ncard := by
    have h2 : ({B, (g : Perm (Fin m)) • B} : Set (Set (Fin m))).ncard = 2 :=
      Set.ncard_pair (Ne.symm hCne)
    have hsub : ({B, (g : Perm (Fin m)) • B} : Set (Set (Fin m))) ⊆ S := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  by_cases h3 : 3 ≤ S.ncard
  · exact blocks_three hKA hDC S hSK hS1 (fun C hC => by rw [hsz C hC]; exact ha) h3
  · have hbS : S.ncard = 2 := by omega
    rw [hbS] at hprod
    refine AltDC.twoPart hm hKA hDC B ha (by omega) ?_
    intro k hk
    by_cases hkB : k • B = B
    · exact Or.inl hkB
    · right
      refine ⟨?_, by omega⟩
      have hd : Disjoint (k • B) B := (hB' k hk).resolve_left hkB
      have hsub : k • B ⊆ Bᶜ := fun x hx hxB => Set.disjoint_left.mp hd hx hxB
      have hc : B.ncard + Bᶜ.ncard = m := by
        have := Set.ncard_add_ncard_compl B
        simpa using this
      exact Set.eq_of_subset_of_ncard_le hsub
        (by rw [Set.ncard_smul_set]; omega) (Set.toFinite _)

end CFSG.Applications.LeanEval.FiveTransitive
