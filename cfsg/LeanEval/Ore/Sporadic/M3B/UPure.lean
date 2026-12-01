module

public import LeanEval.Ore.Sporadic.M3B.UPure10
public import LeanEval.Ore.Sporadic.M3B.Bound32

/-!
# The order-32 lemma for u-pure 2-groups

`upure_card_le`: let `B` be a nondegenerate alternating form on a 12-dimensional `𝔽₃`-space `V`, and
`D` a group of isometries of `B` all of whose elements have 2-power order and all of whose
involutions have an 8-dimensional fixed space. Then `|D| ≤ 32`.

The ingredients are `UData.rank_two` (rank `≤ 2`), `KY.card_le_sixteen` (the centraliser of a Klein
four group has order `≤ 16`) and `UData.pow_eight` (exponent divides 8), assembled by the
group-theoretic `card_le_32`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module Subgroup

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- **The order-32 lemma.** A u-pure 2-group of isometries of `(V, B)` has order at most 32. -/
theorem upure_card_le {DD : Subgroup (Module.End K V)ˣ} (ud : UData B DD) : Nat.card DD ≤ 32 := by
  have cc : ∀ x y : DD, Commute x y → Commute (x : (Module.End K V)ˣ) y := fun x y h =>
    congrArg Subtype.val h.eq
  have cne : ∀ x y : DD, x ≠ y → (x : (Module.End K V)ˣ) ≠ y := fun x y h h' =>
    h (Subtype.ext h')
  apply card_le_32
  · intro g
    obtain ⟨k, hk⟩ := ud.two g g.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  · intro g
    exact Subtype.ext (by simpa using ud.pow_eight g.2)
  · intro d e f hd he hf hde hne hdf hef
    rw [← Subgroup.orderOf_coe] at hd he hf
    rcases ud.rank_two d.2 e.2 f.2 hd he hf (cc _ _ hde) (cne _ _ hne) (cc _ _ hdf) (cc _ _ hef)
      with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  · intro d e hd he hne hdZ
    rw [← Subgroup.orderOf_coe] at hd he
    have hdc : ∀ y : DD, Commute y d := fun y => (mem_center_iff.mp hdZ y)
    set Y := (centralizer ({e} : Set DD)).map DD.subtype with hY
    have k : KY B DD Y d e :=
      { ud := ud
        hY := map_subtype_le _
        hdY := ⟨d, mem_centralizer_singleton_iff.mpr (hdc e).eq.symm, rfl⟩
        heY := ⟨e, mem_centralizer_singleton_iff.mpr rfl, rfl⟩
        hd2 := hd
        he2 := he
        hne := cne _ _ hne
        hcd := by
          rintro _ ⟨y, -, rfl⟩
          exact cc _ _ (hdc y)
        hce := by
          rintro _ ⟨y, hy, rfl⟩
          exact cc _ _ (mem_centralizer_singleton_iff.mp hy) }
    have := k.card_le_sixteen
    rwa [hY, Subgroup.card_map_of_injective DD.subtype_injective] at this

end CFSG.LeanEval.Ore.M3B.UPure
