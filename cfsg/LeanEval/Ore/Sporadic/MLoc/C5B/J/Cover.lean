module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2Class

/-!
# C5B-J: `hcover`

Every involution `t ≠ 1, w` of `C(z) ⊓ C(w)` has `5⁴ ∣ |C(z) ⊓ C(t)|`.

Abstract form (`hcover_G`, in `G = C(z)` with a `JSetup`): by `invol_class`, `t` is `Cs`-conjugate to
`1`, `w`, `v'` or `v''`; `1` and `w` are excluded (`w` is central in `Cs`); the centraliser order is
conjugation-invariant; for `v'`, `v''` the divisibility is the isolation hypothesis (`hvp5`, `hvpp5`),
to be supplied by the `five_pow_dvd_isol` instances.  `hcover_ambient` transports to `C(z) ⊓ C(w) ≤ X`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData T2

theorem card_centralizer_conj {G : Type*} [Group G] (c t : G) :
    Nat.card (Subgroup.centralizer ({c * t * c⁻¹} : Set G)) =
      Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  symm
  refine Nat.card_congr ((MulAut.conj c).toEquiv.subtypeEquiv fun x => ?_)
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulAut.conj_apply]
  constructor
  · intro hx
    calc c * x * c⁻¹ * (c * t * c⁻¹) = c * (x * t) * c⁻¹ := by group
      _ = c * (t * x) * c⁻¹ := by rw [hx]
      _ = c * t * c⁻¹ * (c * x * c⁻¹) := by group
  · intro hx
    calc x * t = c⁻¹ * (c * x * c⁻¹ * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * (c * t * c⁻¹ * (c * x * c⁻¹)) * c := by rw [hx]
      _ = t * x := by group

namespace JSetup

variable {G : Type*} [Group G] {D : HeisData G} [Finite G] {S : JSetup D}

/-- `hcover` inside `G`, from the isolation facts for `v'`, `v''` -/
theorem hcover_G (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000)
    (aw : Act D S.w (wm Ww)) (sw : S.w ^ 2 = 1)
    {xvp xvpp : G} (hvp : xvp ∈ S.Cs) (hvpp : xvpp ∈ S.Cs)
    (avp : Act D xvp (wm Wvp)) (avpp : Act D xvpp (wm Wvpp))
    (svp : xvp ^ 2 = 1) (svpp : xvpp ^ 2 = 1)
    (hvp5 : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xvp} : Set G)))
    (hvpp5 : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xvpp} : Set G))) :
    ∀ t ∈ S.Cs, t * t = 1 → t ≠ 1 → t ≠ S.w →
      5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  intro t ht ht2 ht1 htw
  have hwCs : S.w ∈ S.Cs := Subgroup.mem_centralizer_singleton_iff.2 rfl
  obtain ⟨c, hc, h⟩ := S.invol_class hT hCs ht (by rw [pow_two]; exact ht2) hwCs hvp hvpp aw avp avpp
    sw svp svpp
  rw [← card_centralizer_conj c t]
  rcases h with h | h | h | h
  · exact absurd (by
      have : t = c⁻¹ * 1 * c := by rw [← h]; group
      simpa using this) ht1
  · refine absurd ?_ htw
    have hcw : c * S.w = S.w * c := (Subgroup.mem_centralizer_singleton_iff.1 hc)
    calc t = c⁻¹ * (c * t * c⁻¹) * c := by group
      _ = c⁻¹ * S.w * c := by rw [h]
      _ = S.w := by rw [mul_assoc, ← hcw]; group
  · rw [h]; exact hvp5
  · rw [h]; exact hvpp5

end JSetup

/-- `|C(z) ⊓ C(t)|` is the order of the centraliser of `t` in `C(z)` -/
theorem card_inf_centralizer_eq {X : Type*} [Group X] (z t : X)
    (htz : t ∈ Subgroup.centralizer ({z} : Set X)) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({t} : Set X)) =
      Nat.card (Subgroup.centralizer ({(⟨t, htz⟩ : Subgroup.centralizer ({z} : Set X))} :
        Set (Subgroup.centralizer ({z} : Set X)))) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subgroup.mem_centralizer_singleton_iff.2
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 x.2.2))⟩
      invFun := fun y => ⟨y.1.1, y.1.2, Subgroup.mem_centralizer_singleton_iff.2
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 y.2))⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

/-- `hcover` for `C(z) ⊓ C(w)` in an ambient group, from `hcover` in `G = C(z)` -/
theorem hcover_ambient {X : Type*} [Group X] (z w : X)
    (hwz : w ∈ Subgroup.centralizer ({z} : Set X))
    (hG : ∀ t' ∈ Subgroup.centralizer ({(⟨w, hwz⟩ : Subgroup.centralizer ({z} : Set X))} :
        Set (Subgroup.centralizer ({z} : Set X))),
      t' * t' = 1 → t' ≠ 1 → t' ≠ ⟨w, hwz⟩ →
      5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({t'} : Set (Subgroup.centralizer ({z} : Set X)))))
    : ∀ t ∈ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X),
      t * t = 1 → t ≠ 1 → t ≠ w →
      5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({t} : Set X)) := by
  intro t ht ht2 ht1 htw
  rw [card_inf_centralizer_eq z t ht.1]
  refine hG ⟨t, ht.1⟩ (Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext
    (Subgroup.mem_centralizer_singleton_iff.1 ht.2))) (Subtype.ext ht2) ?_ ?_
  · intro h; exact ht1 (congrArg Subtype.val h)
  · intro h; exact htw (congrArg Subtype.val h)

end CFSG.LeanEval.Ore.M.C5B
