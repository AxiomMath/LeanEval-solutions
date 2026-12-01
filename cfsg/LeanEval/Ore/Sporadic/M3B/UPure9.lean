module

public import LeanEval.Ore.Sporadic.M3B.UPure8

/-!
# u-pure 2-groups, part 9: `|C_D(⟨d, e⟩)| ≤ 16`

`KY.card_le_sixteen`: assemble the three-subgroup cover.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

instance finite_V : Finite V := Module.finite_of_finite K
instance finite_end : Finite (V →ₗ[K] V) := Module.finite_of_finite K

/-- `|{y : y = ±1 on Pa}| ≤ 2 |{y : y = 1 on Pa}| ≤ 16`. -/
theorem card_pmSub_le {Y : Subgroup (Module.End K V)ˣ} {Pa Pb : Submodule K V}
    (sta : ∀ y ∈ Y, ∀ v ∈ Pa, (y : V →ₗ[K] V) v ∈ Pa)
    (stb : ∀ y ∈ Y, ∀ v ∈ Pb, (y : V →ₗ[K] V) v ∈ Pb) (hPb2 : finrank K Pb = 2)
    {x : (Module.End K V)ˣ} (hx : x ∈ Y) (hxa : ∀ v ∈ Pa, (x : V →ₗ[K] V) v = -v)
    (faith : ∀ z ∈ Y, (∀ v ∈ Pa, (z : V →ₗ[K] V) v = v) → (∀ v ∈ Pb, (z : V →ₗ[K] V) v = v) →
      z = 1)
    (types : ∀ y ∈ Y, PM (y : V →ₗ[K] V) Pb ∨
      ∀ v ∈ Pb, (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) = -v) :
    Nat.card (pmSub Y Pa sta) ≤ 16 := by
  set T := trivSub Y Pa sta with hT
  have hTcard : Nat.card T ≤ 8 := by
    refine two_dim_card hPb2 (fun t : T => ((t : (Module.End K V)ˣ) : V →ₗ[K] V))
      (fun t v hv => stb _ t.2.1 v hv) (fun t => ?_) (fun t t' h => ?_)
    · rcases types _ t.2.1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hz := faith ((t : (Module.End K V)ˣ)⁻¹ * t') (Y.mul_mem (Y.inv_mem t.2.1) t'.2.1)
        (fun v hv => by
          rw [Units.val_mul, Module.End.mul_apply, t'.2.2 v hv]
          exact (T.inv_mem t.2).2 v hv)
        (fun v hv => by
          rw [Units.val_mul, Module.End.mul_apply, ← h v hv, units_inv_apply])
      exact Subtype.ext (inv_mul_eq_one.mp hz)
  have hxinv : ∀ v ∈ Pa, ((x⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v := by
    intro v hv
    have h1 := apply_units_inv x v
    rw [hxa _ (sta _ (Y.inv_mem hx) v hv)] at h1
    calc ((x⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v
        = -(-(((x⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v)) := (neg_neg _).symm
      _ = -v := by rw [h1]
  have hsub : ((pmSub Y Pa sta : Subgroup (Module.End K V)ˣ) : Set (Module.End K V)ˣ) ⊆
      (T : Set (Module.End K V)ˣ) ∪ (fun t => x * t) '' (T : Set (Module.End K V)ˣ) := by
    rintro y ⟨hy, hpm | hpm⟩
    · exact Or.inl ⟨hy, hpm⟩
    · refine Or.inr ⟨x⁻¹ * y, ⟨Y.mul_mem (Y.inv_mem hx) hy, fun v hv => ?_⟩, by simp⟩
      rw [Units.val_mul, Module.End.mul_apply, hpm v hv, map_neg, hxinv v hv, neg_neg]
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le (T : Set (Module.End K V)ˣ)
    ((fun t => x * t) '' (T : Set (Module.End K V)ˣ))
  have h3 := Set.ncard_image_le (f := fun t => x * t) (Set.toFinite (T : Set (Module.End K V)ˣ))
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq] at hTcard
  omega

theorem card_subgroupOf_eq {H Y : Subgroup (Module.End K V)ˣ} (h : H ≤ Y) :
    Nat.card (H.subgroupOf Y) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

theorem card_subgroupOf_le' (H Y : Subgroup (Module.End K V)ˣ) :
    Nat.card (H.subgroupOf Y) ≤ Nat.card H := by
  refine Nat.card_le_card_of_injective (fun g => (⟨g.1.1, g.2⟩ : H)) ?_
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

namespace KY

variable {DD Y : Subgroup (Module.End K V)ˣ} {d e : (Module.End K V)ˣ} (k : KY B DD Y d e)
include k

/-- **`|C_D(⟨d, e⟩)| ≤ 16`.** -/
theorem card_le_sixteen : Nat.card Y ≤ 16 := by
  have c1 := card_pmSub_le (Pa := fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V))
    (Pb := negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V)) k.st1 k.st2 k.kd.dims.2.2.1 k.heY
    k.eP1 (fun z hz ha hb => k.faithDE hz ha hb) (fun y hy => k.type2 hy)
  have c2 := card_pmSub_le (Pa := negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V))
    (Pb := negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V)) k.st2 k.st3 k.kd.dims.2.2.2 k.hdY
    k.dP2 (fun z hz ha hb => k.faithD hz ha hb) (fun y hy => k.type3 hy)
  have c3 := card_pmSub_le (Pa := negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V))
    (Pb := fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V)) k.st3 k.st1 k.kd.dims.2.1 k.hdY
    k.dP3 (fun z hz ha hb => k.faithE hz hb ha) (fun y hy => k.type1 hy)
  set K1 := pmSub Y _ k.st1
  set K2 := pmSub Y _ k.st2
  set K3 := pmSub Y _ k.st3
  set E := kleinSub d e (mul_self_of_orderOf k.hd2) (mul_self_of_orderOf k.he2) k.hde
  have hK1 : K1 ≤ Y := fun y hy => hy.1
  have hK2 : K2 ≤ Y := fun y hy => hy.1
  have hK3 : K3 ≤ Y := fun y hy => hy.1
  have hE : ∀ {y}, y = 1 ∨ y = d ∨ y = e ∨ y = d * e → y ∈ E := by
    intro y h
    show y ∈ ({1, d, e, d * e} : Set (Module.End K V)ˣ)
    simpa using h
  have key := card_le_of_three_cover (K1.subgroupOf Y) (K2.subgroupOf Y) (K3.subgroupOf Y)
    (E.subgroupOf Y) (fun g => by
      simp only [Subgroup.mem_subgroupOf]
      rcases k.cover g.2 with h | h | h
      · exact Or.inl ⟨g.2, h⟩
      · exact Or.inr (Or.inl ⟨g.2, h⟩)
      · exact Or.inr (Or.inr ⟨g.2, h⟩))
    (fun g hg => by
      simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf] at hg ⊢
      exact hE (k.pair12 g.2 hg.1.2 hg.2.2))
    (fun g hg => by
      simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf] at hg ⊢
      exact hE (k.pair13 g.2 hg.1.2 hg.2.2))
    (fun g hg => by
      simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf] at hg ⊢
      exact hE (k.pair23 g.2 hg.1.2 hg.2.2))
    (m := 4) ((card_subgroupOf_le' E Y).trans (card_kleinSub_le _ _ _ _ _))
    (by rw [card_subgroupOf_eq hK1]; exact c1) (by rw [card_subgroupOf_eq hK2]; exact c2)
    (by rw [card_subgroupOf_eq hK3]; exact c3)
  simpa using key

end KY

end CFSG.LeanEval.Ore.M3B.UPure
