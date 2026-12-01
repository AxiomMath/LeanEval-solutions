module

public import CFSG.LieType.Chevalley.ParabolicRadicalLevi
public import CFSG.LieType.Chevalley.GraphFixedOrbitCollection
public import CFSG.LieType.Chevalley.LongestElement
public import CFSG.LieType.Chevalley.WeylRootTransport
public import CFSG.LieType.Chevalley.RootIdealNormality
public import CFSG.LieType.Chevalley.SimpleWeylComplement

/-!
# The opposite radical via the longest Weyl element

`w₀` carries the roots of the opposite radical to positive roots, so the opposite radical is a
conjugate of a positive root span.  This gives the product normal form and the normalisation by
the Levi subgroup.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Roots of the opposite radical. -/
@[expose] def oppRoots (τ : Tag) (J : Set (Fin τ.rank)) : Set (Fin τ.rank → ℤ) :=
  {α | IsRoot τ α ∧ -α ∈ parabolicRadicalRoots τ J}

theorem oppRoots_closed (J : Set (Fin τ.rank)) :
    ∀ α ∈ oppRoots τ J, ∀ β ∈ oppRoots τ J, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      IsRoot τ (a • α + b • β) → a • α + b • β ∈ oppRoots τ J := by
  intro α hα β hβ a b ha hb hr
  refine ⟨hr, ?_⟩
  have h := add_mem_parabolicRadicalRoots (J := J) (α := -α) (β := -β)
    ⟨hα.2.1.1, hα.2.1.2⟩ hβ.2 (a := a) (b := b) ha hb (by
      have : a • -α + b • -β = -(a • α + b • β) := by rw [smul_neg, smul_neg, neg_add]
      rw [this]; exact IsRoot.neg hr)
  have e : a • -α + b • -β = -(a • α + b • β) := by rw [smul_neg, smul_neg, neg_add]
  rwa [e] at h

/-- `w₀` data: image of the opposite roots is a closed set of positive roots. -/
theorem exists_w0_oppRoots (J : Set (Fin τ.rank)) :
    ∃ w₀ : WeylGroup τ, w₀ ^ 2 = 1 ∧ (∀ α ∈ oppRoots τ J, IsRoot τ (w₀ • α) ∧ 0 < height (w₀ • α)) := by
  obtain ⟨w₀, -, -, himg, hsq, -⟩ := weyl_longest_element τ
  refine ⟨w₀, hsq, fun α hα => ⟨IsRoot.smul hα.1 w₀, ?_⟩⟩
  have hpos : IsRoot τ (-α) ∧ 0 < height (-α) := hα.2.1
  have : w₀ • (-α) ∈ (fun α => w₀ • α) '' {α | IsRoot τ α ∧ 0 < height α} := ⟨-α, hpos, rfl⟩
  rw [himg] at this
  have h2 := this.2
  rw [smul_neg, height_neg] at h2
  omega

theorem smul_image_closed (J : Set (Fin τ.rank)) (w₀ : WeylGroup τ) :
    ∀ α ∈ (fun α => w₀ • α) '' oppRoots τ J, ∀ β ∈ (fun α => w₀ • α) '' oppRoots τ J,
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IsRoot τ (a • α + b • β) →
      a • α + b • β ∈ (fun α => w₀ • α) '' oppRoots τ J := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb hr
  have e : a • (w₀ • α) + b • (w₀ • β) = w₀ • (a • α + b • β) := by
    rw [smul_add, smul_comm a w₀ α, smul_comm b w₀ β]
  rw [e] at hr ⊢
  exact ⟨_, oppRoots_closed J α hα β hβ a b ha hb ((isRoot_smul_iff w₀).1 hr), rfl⟩

theorem oppRoots_finite (J : Set (Fin τ.rank)) : (oppRoots τ J).Finite :=
  (finite_setOf_isRoot τ).subset fun α hα => hα.1

/-- Product normal form for the opposite radical. -/
theorem opp_rep (J : Set (Fin τ.rank)) (y : ModGL τ K) (hy : y ∈ rootSpan τ K (oppRoots τ J)) :
    ∃ L : List ((Fin τ.rank → ℤ) × K), (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, p.1 ∈ oppRoots τ J) ∧
      y = (L.map fun p => pinnedX τ K p.1 p.2).prod := by
  classical
  obtain ⟨w₀, hsq, hpos⟩ := exists_w0_oppRoots (τ := τ) J
  have hww : ∀ v : Fin τ.rank → ℤ, w₀ • w₀ • v = v := fun v => by
    rw [← mul_smul, ← pow_two, hsq, one_smul]
  obtain ⟨hmapS, hmapR, -⟩ := canonical_weyl_root_transport τ K
  set n := canonicalRep (coxeterSystem τ) K w₀ with hn
  set S' := (fun α => w₀ • α) '' oppRoots τ J with hS'
  have hy' : n * y * n⁻¹ ∈ rootSpan τ K S' := by
    rw [← hmapS w₀ _ (by intro _ hα; exact hα.1)]
    exact ⟨y, hy, rfl⟩
  have hfin : S'.Finite := (oppRoots_finite J).image _
  obtain ⟨l, hl, hlm⟩ := exists_list_of_finite hfin
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq K (S := S')
    (by rintro _ ⟨α, hα, rfl⟩; exact hpos α hα) (smul_image_closed J w₀) hl hlm hy'
  have hd : ∀ β ∈ S', ∃ d : K, n⁻¹ * pinnedX τ K β (c β) * n = pinnedX τ K (w₀ • β) d := by
    rintro β ⟨α, hα, rfl⟩
    have hmem : pinnedX τ K (w₀ • α) (c (w₀ • α)) ∈
        (rootSubgroup τ K α).map (MulAut.conj n).toMonoidHom := by
      rw [hmapR w₀ α hα.1]
      exact mem_rootSubgroup.2 ⟨_, rfl⟩
    obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.1 hmem
    obtain ⟨d, rfl⟩ := mem_rootSubgroup.1 hg
    refine ⟨d, ?_⟩
    rw [hww]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgx
    rw [← hgx]; group
  choose! d hd using hd
  have hconj : ∀ l' : List (Fin τ.rank → ℤ), (∀ β ∈ l', β ∈ S') →
      n⁻¹ * (l'.map fun β => pinnedX τ K β (c β)).prod * n =
        (l'.map fun β => pinnedX τ K (w₀ • β) (d β)).prod := by
    intro l' hl'
    induction l' with
    | nil => simp
    | cons β l' ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← hd β (hl' β (List.mem_cons_self ..)),
        ← ih fun γ hγ => hl' γ (List.mem_cons_of_mem _ hγ)]
      group
  refine ⟨l.map fun β => (w₀ • β, d β), ?_, ?_, ?_⟩
  · rw [List.map_map]
    have : (Prod.fst ∘ fun β => (w₀ • β, d β)) = fun β => w₀ • β := rfl
    rw [this]
    exact hl.map (fun a b h => smul_left_cancel w₀ h)
  · intro p hp
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hp
    obtain ⟨α, hα, rfl⟩ := (hlm β).1 hβ
    show w₀ • w₀ • α ∈ oppRoots τ J
    rw [hww]; exact hα
  · rw [List.map_map]
    have : ((fun p : (Fin τ.rank → ℤ) × K => pinnedX τ K p.1 p.2) ∘ fun β => (w₀ • β, d β)) =
        fun β => pinnedX τ K (w₀ • β) (d β) := rfl
    rw [this, ← hconj l fun β hβ => (hlm β).1 hβ, hc]
    group

theorem conj_mem_normalizer {G : Type*} [Group G] (P : Subgroup G) (n x : G)
    (hx : x ∈ Subgroup.normalizer (P : Set G)) :
    n * x * n⁻¹ ∈ Subgroup.normalizer ((P.map (MulAut.conj n).toMonoidHom : Subgroup G) : Set G) := by
  have key : ∀ q, q ∈ P.map (MulAut.conj n).toMonoidHom ↔ n⁻¹ * q * n ∈ P := by
    intro q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hp
    · intro h
      exact ⟨n⁻¹ * q * n, h, by simp [MulAut.conj_apply, mul_assoc]⟩
  rw [Subgroup.mem_normalizer_iff]
  intro q
  rw [key, key]
  have : n⁻¹ * (n * x * n⁻¹ * q * (n * x * n⁻¹)⁻¹) * n = x * (n⁻¹ * q * n) * x⁻¹ := by group
  rw [this]
  exact Subgroup.mem_normalizer_iff.1 hx _

theorem reflect_oppRoots (J : Set (Fin τ.rank)) {j : Fin τ.rank} (hj : j ∈ J) :
    reflect τ j '' oppRoots τ J = oppRoots τ J := by
  have hneg : ∀ v : Fin τ.rank → ℤ, reflect τ j (-v) = -reflect τ j v := fun v => by
    rw [← simple_smul, ← simple_smul, smul_neg]
  refine Set.Subset.antisymm ?_ fun α hα => ⟨reflect τ j α, ?_, reflect_reflect τ j α⟩
  · rintro _ ⟨α, hα, rfl⟩
    refine ⟨IsRoot.reflect j hα.1, ?_⟩
    rw [← hneg]
    exact reflect_mem_parabolicRadicalRoots hj hα.2
  · refine ⟨IsRoot.reflect j hα.1, ?_⟩
    rw [← hneg]
    exact reflect_mem_parabolicRadicalRoots hj hα.2

theorem weylElt_mem_normalizer_opp (J : Set (Fin τ.rank)) {j : Fin τ.rank} (hj : j ∈ J) :
    weylElt τ K j 1 ∈ Subgroup.normalizer (rootSpan τ K (oppRoots τ J) : Set (ModGL τ K)) := by
  refine mem_normalizer_of_map_eq ?_
  rw [map_conj_weylElt_rootSpan K j 1 (by intro _ hα; exact hα.1), reflect_oppRoots J hj]

theorem yUnit_mem_normalizer_opp (J : Set (Fin τ.rank)) {j : Fin τ.rank} (hj : j ∈ J) (c : K) :
    yUnit τ K j c ∈ Subgroup.normalizer (rootSpan τ K (oppRoots τ J) : Set (ModGL τ K)) := by
  obtain ⟨w₀, -, -, himg, hsq, -⟩ := weyl_longest_element τ
  have hww : ∀ v : Fin τ.rank → ℤ, w₀ • w₀ • v = v := fun v => by
    rw [← mul_smul, ← pow_two, hsq, one_smul]
  have hnp : ∀ ν : Fin τ.rank → ℤ, IsRoot τ ν → height ν < 0 →
      IsRoot τ (w₀ • ν) ∧ 0 < height (w₀ • ν) := by
    intro ν hν hh
    have : ν ∈ (fun α => w₀ • α) '' {α | IsRoot τ α ∧ 0 < height α} := by
      rw [himg]; exact ⟨hν, hh⟩
    obtain ⟨μ, hμ, rfl⟩ := this
    rw [hww]; exact hμ
  obtain ⟨hmapS, hmapR, -⟩ := canonical_weyl_root_transport τ K
  set n := canonicalRep (coxeterSystem τ) K w₀ with hn
  set S' := (fun α => w₀ • α) '' oppRoots τ J with hS'
  set α₀ : Fin τ.rank → ℤ := Pi.single j 1 with hα₀
  set γ₀ : Fin τ.rank → ℤ := -α₀ with hγ₀
  have hα₀r : IsRoot τ α₀ := isRoot_single τ j
  have hγ₀r : IsRoot τ γ₀ := isRoot_neg_single τ j
  have hγ₀h : height γ₀ < 0 := by rw [hγ₀, height_neg, hα₀, height_single]; omega
  obtain ⟨hδr, hδp⟩ := hnp γ₀ hγ₀r hγ₀h
  set δ := w₀ • γ₀ with hδ
  have hS'pos : ∀ α ∈ S', IsRoot τ α ∧ 0 < height α := by
    rintro _ ⟨α, hα, rfl⟩
    refine hnp α hα.1 ?_
    have := hα.2.1.2
    rw [height_neg] at this; omega
  obtain ⟨hle, hnorm⟩ := positive_root_ideal_normality τ K (J := S') (S := insert δ S')
    (Set.subset_insert _ _) (by
      rintro α (rfl | hα)
      · exact ⟨hδr, hδp⟩
      · exact hS'pos α hα) (by
      intro α hα β hβ a b ha hb hr
      rcases hα with rfl | hα
      · obtain ⟨β0, hβ0, rfl⟩ := hβ
        have e : a • (w₀ • γ₀) + b • (w₀ • β0) = w₀ • (a • γ₀ + b • β0) := by
          rw [smul_add, smul_comm a w₀ γ₀, smul_comm b w₀ β0]
        rw [e] at hr ⊢
        have hr' := (isRoot_smul_iff w₀).1 hr
        refine ⟨_, ?_, rfl⟩
        refine ⟨hr', ?_⟩
        have e2 : -(a • γ₀ + b • β0) = a • α₀ + b • (-β0) := by
          rw [hγ₀, smul_neg, smul_neg, neg_add, neg_neg]
        rw [e2]
        refine add_mem_parabolicRadicalRoots (J := J) ⟨hα₀r, ?_⟩ hβ0.2 ha hb ?_
        · rw [hα₀, height_single]; exact one_pos
        · rw [← e2]; exact IsRoot.neg hr'
      · exact smul_image_closed J w₀ α hα β hβ a b ha hb hr)
  have hN : rootSpan τ K (insert δ S') ≤ Subgroup.normalizer (rootSpan τ K S' : Set (ModGL τ K)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 hnorm
  have hmem : yUnit τ K j c ∈ (rootSubgroup τ K δ).map (MulAut.conj n).toMonoidHom := by
    rw [hmapR w₀ δ hδr, hδ, hww, ← pinnedX_neg_single]
    exact mem_rootSubgroup.2 ⟨_, rfl⟩
  obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 hmem
  obtain ⟨t, rfl⟩ := mem_rootSubgroup.1 hx
  have hxN := hN (pinnedX_mem_rootSpan (Set.mem_insert _ _) t)
  have h1 := conj_mem_normalizer _ n _ hxN
  have h2 : (rootSpan τ K S').map (MulAut.conj n).toMonoidHom = rootSpan τ K (oppRoots τ J) := by
    rw [hmapS w₀ S' (fun α hα => (hS'pos α hα).1), hS', Set.image_image]
    simp only [hww, Set.image_id']
  rw [h2] at h1
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxy
  rw [← hxy]
  exact h1

theorem levi_le_normalizer_opp (J : Set (Fin τ.rank)) :
    parabolicLevi τ K J ≤ Subgroup.normalizer (rootSpan τ K (oppRoots τ J) : Set (ModGL τ K)) := by
  refine sup_le (torusGroup_le_normalizer_rootSpan fun α hα => hα.1)
    ((Subgroup.closure_le _).2 ?_)
  rintro g ⟨j, hj, c, rfl | rfl⟩
  · have hw := weylElt_mem_normalizer_opp (K := K) J hj
    have hy := yUnit_mem_normalizer_opp (K := K) J hj (-c)
    have e : xUnit τ K j c = (weylElt τ K j 1)⁻¹ * yUnit τ K j (-c) * weylElt τ K j 1 := by
      rw [yUnit_eq_conj, neg_neg]; group
    rw [e]
    exact mul_mem (mul_mem (inv_mem hw) hy) hw
  · exact yUnit_mem_normalizer_opp J hj c

end CFSG.LeanEval.Ore.ExcSmall.Fpf
