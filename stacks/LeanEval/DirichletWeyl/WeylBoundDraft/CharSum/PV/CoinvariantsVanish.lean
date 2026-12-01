module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV-d: coinvariants of a twist of an irreducible rank-2 representation vanish

Linear-algebra core of `PVVanishing.C_two` (`H²_c(U_g, G_κ) = 0`, BLUEPRINT-CS-L1.md, V3/V4).  By
`LAdicSheaf.exists_linearEquiv_compactSupportSheafCohomology_two_levelModule_natural`
(`CurveTopCohomologyCoinvariantsNatural.lean`), `H²_c(U_g, G_κ)` is the module of coinvariants of the
geometric fundamental group acting on `G_κ`.  A nonzero coinvariant space of a rank-2 representation
yields a rank-one quotient, hence an invariant line (the kernel), contradicting geometric
irreducibility of `G` (V3: no invariant line).

* `twistRep ρ κ`: the representation `h ↦ κ h • ρ h`.
* `subsingleton_coinvariants_twist`: if `ρ` has no stable line and `dim V = 2`, the coinvariants of
  `twistRep ρ κ` vanish.
-/

@[expose] public section

open Module

namespace DirichletWeylBound.CharSum.PV

variable {K V H : Type*} [Field K] [AddCommGroup V] [Module K V] [Group H]

/-- Twist of a representation by a character `κ : H →* Kˣ`: `h ↦ κ h • ρ h`. -/
def twistRep (ρ : Representation K H V) (κ : H →* Kˣ) : Representation K H V where
  toFun h := ((κ h : Kˣ) : K) • ρ h
  map_one' := by simp
  map_mul' a b := by
    ext v
    simp [mul_smul, smul_comm (κ a : K) (κ b : K)]

@[simp] lemma twistRep_apply (ρ : Representation K H V) (κ : H →* Kˣ) (h : H) (v : V) :
    twistRep ρ κ h v = ((κ h : Kˣ) : K) • ρ h v := rfl

/-- **Coinvariants of a twist of an irreducible rank-2 representation vanish**: if `dim V = 2` and no
line of `V` is stable under all `ρ h`, then `(V ⊗ κ)_H = 0`. -/
theorem subsingleton_coinvariants_twist [FiniteDimensional K V] (hV : finrank K V = 2)
    (ρ : Representation K H V) (κ : H →* Kˣ)
    (hρ : ∀ L : Submodule K V, finrank K L = 1 → ∃ h : H, ∃ w ∈ L, ρ h w ∉ L) :
    Subsingleton (Representation.Coinvariants (twistRep ρ κ)) := by
  by_contra hne
  have hlt : Representation.Coinvariants.ker (twistRep ρ κ) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hne ?_
    refine ⟨fun x y => ?_⟩
    induction x using Representation.Coinvariants.induction_on with | _ x
    induction y using Representation.Coinvariants.induction_on with | _ y
    rw [Representation.Coinvariants.mk_eq_iff, htop]; trivial
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hinv : ∀ h w, f (twistRep ρ κ h w) = f w := fun h w => by
    have := hle (Representation.Coinvariants.sub_mem_ker (ρ := twistRep ρ κ) h w)
    simpa [sub_eq_zero] using this
  have hrange : finrank K (LinearMap.range f) = 1 := by
    have : LinearMap.range f = ⊤ := by
      obtain ⟨v, hv⟩ := not_forall.1 fun h => hf0 (LinearMap.ext h)
      refine LinearMap.range_eq_top.2 fun c => ⟨(c / f v) • v, ?_⟩
      simp only [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ c hv
    rw [this]; simp
  have hL : finrank K (LinearMap.ker f) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    omega
  obtain ⟨h, w, hw, hn⟩ := hρ _ hL
  apply hn
  have hfw : f w = 0 := hw
  have h1 : f (twistRep ρ κ h w) = 0 := by rw [hinv, hfw]
  have : ρ h w = ((κ h⁻¹ : Kˣ) : K) • twistRep ρ κ h w := by
    simp [← mul_smul, ← Units.val_mul, ← map_mul]
  rw [this]
  show f _ = 0
  rw [map_smul, h1, smul_zero]

/-- **Subgroup version**: the coinvariants of a subgroup `H ≤ Γ` (e.g. the geometric fundamental group)
on `κ ⊗ ρ` vanish if `ρ|_H` has no stable line, `dim V = 2`. -/
theorem subsingleton_coinvariants_twist_subgroup {Γ : Type*} [Group Γ] [FiniteDimensional K V]
    (hV : finrank K V = 2) (H : Subgroup Γ) (ρ : Representation K Γ V) (κ : Γ →* Kˣ)
    (hρ : ∀ L : Submodule K V, finrank K L = 1 → ∃ h ∈ H, ∃ w ∈ L, ρ h w ∉ L) :
    Subsingleton (Representation.Coinvariants (twistRep (ρ.comp H.subtype) (κ.comp H.subtype))) :=
  subsingleton_coinvariants_twist hV _ _ fun L hL => by
    obtain ⟨h, hh, w, hw, hn⟩ := hρ L hL
    exact ⟨⟨h, hh⟩, w, hw, hn⟩

/-- Transport along a linear equivalence: any module `C ≃ₗ` the twisted coinvariants vanishes. -/
theorem subsingleton_of_linearEquiv_coinvariants_twist {C : Type*} [AddCommGroup C] [Module K C]
    [FiniteDimensional K V] (hV : finrank K V = 2) (ρ : Representation K H V) (κ : H →* Kˣ)
    (hρ : ∀ L : Submodule K V, finrank K L = 1 → ∃ h : H, ∃ w ∈ L, ρ h w ∉ L)
    (e : C ≃ₗ[K] Representation.Coinvariants (twistRep ρ κ)) : Subsingleton C :=
  have := subsingleton_coinvariants_twist hV ρ κ hρ
  e.toEquiv.subsingleton

end DirichletWeylBound.CharSum.PV
