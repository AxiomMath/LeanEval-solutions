module

public import LeanEval.FiveTransitive.G2RadField
public import LeanEval.FiveTransitive.HeisCtr

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open scoped Pointwise

variable {F : Type*} [Field F] [Finite F]

/-- Torus scaling of a root group `z : F → K` gives many conjugates of every proper subgroup. -/
theorem card_le_card_conj_of_scalingD {K : Type*} [Group K] [Finite K]
    (Dsub : Subgroup K) (z : Multiplicative F →* K) (hz : Function.Injective z)
    (hlam : ∀ lam : Fˣ, ∃ k ∈ Dsub, ∀ c : F,
      k * z (Multiplicative.ofAdd c) * k⁻¹ = z (Multiplicative.ofAdd ((lam : F) * c)))
    (Z0 : Subgroup K) (h0 : Z0 ≤ z.range) (hne : Z0 ≠ z.range) :
    Nat.card Z0 ≤ Nat.card (Set.range fun k : Dsub => Z0.map (MulAut.conj k.1).toMonoidHom) := by
  classical
  let ψ : Subgroup K → AddSubgroup F := fun W => Subgroup.toAddSubgroup (W.comap z)
  have hψ : ∀ W c, c ∈ ψ W ↔ z (Multiplicative.ofAdd c) ∈ W := fun W c => Iff.rfl
  set A := ψ Z0 with hAdef
  have hAcard : Nat.card A = Nat.card Z0 := by
    have h1 : Nat.card ((Z0.comap z).map z) = Nat.card (Z0.comap z) :=
      Subgroup.card_map_of_injective hz
    rw [Subgroup.map_comap_eq_self h0] at h1
    rw [h1]
    exact Nat.card_congr (Equiv.refl _) |>.trans (Nat.card_congr (Equiv.refl _))
  have hAtop : A ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm h0 ?_
    rintro _ ⟨x, rfl⟩
    have : Multiplicative.toAdd x ∈ A := by rw [h]; trivial
    exact (hψ Z0 _).1 this
  have hsub : (MulAction.orbit Fˣ A : Set (AddSubgroup F)) ⊆
      ψ '' Set.range fun k : Dsub => Z0.map (MulAut.conj k.1).toMonoidHom := by
    rintro B ⟨lam, rfl⟩
    obtain ⟨k, hkD, hk⟩ := hlam lam
    refine ⟨Z0.map (MulAut.conj k).toMonoidHom, ⟨⟨k, hkD⟩, rfl⟩, ?_⟩
    ext c
    rw [hψ]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, hwc⟩
      obtain ⟨x, hx⟩ := h0 hw
      have hxA : Multiplicative.toAdd x ∈ A := (hψ Z0 _).2 (by simpa using hx ▸ hw)
      have : z (Multiplicative.ofAdd (lam * Multiplicative.toAdd x)) =
          z (Multiplicative.ofAdd c) := by
        rw [← hk, ← hwc, ← hx]; rfl
      have h2 := Multiplicative.ofAdd.injective (hz this)
      refine AddSubgroup.mem_smul_pointwise_iff_exists _ _ _ |>.2 ⟨_, hxA, ?_⟩
      rw [Units.smul_def, smul_eq_mul, h2]
    · intro hc
      obtain ⟨s, hs, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists _ _ _).1 hc
      refine ⟨z (Multiplicative.ofAdd s), (hψ Z0 s).1 hs, ?_⟩
      rw [hk, Units.smul_def, smul_eq_mul]
  have hfin : (Set.range fun k : Dsub => Z0.map (MulAut.conj k.1).toMonoidHom).Finite :=
    Set.finite_range _
  have h1 : (MulAction.orbit Fˣ A : Set (AddSubgroup F)).ncard ≤
      (Set.range fun k : Dsub => Z0.map (MulAut.conj k.1).toMonoidHom).ncard :=
    (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
  have h2 := card_le_card_orbit_units A hAtop
  rw [hAcard, Nat.card_coe_set_eq] at h2
  rw [Nat.card_coe_set_eq]
  exact h2.trans h1

end CFSG.Applications.LeanEval.FiveTransitive
