module

public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# E3: the group-theoretic core of the descent from `F̄` to `F` (see `blueprint/B-LNT-E123.md`)

`G = A(K)`, `Y = A(K')`, `X = B(F̄)`, `X₀ = B(F)`; `Γ = Aut(F̄/F)` acts on `X` and `Y`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent.E123

/-- A finitely generated group has finitely generated subgroups / sources of injections into
finitely generated abelian groups. -/
theorem addGroup_fg_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Injective f) (h : AddGroup.FG H) : AddGroup.FG G := by
  haveI : Module.Finite ℤ H := (Module.Finite.iff_addGroup_fg).2 h
  haveI : IsNoetherian ℤ H := inferInstance
  have : Module.Finite ℤ G :=
    Module.Finite.of_injective (R := ℤ) (N := H) f.toIntLinearMap hf
  exact (Module.Finite.iff_addGroup_fg).1 this

/-- **Galois bookkeeping.**  Let `Γ` act on abelian groups `X ⊇ X₀` (with `X₀` a copy of the fixed
points) and `Y ⊇ G`, `τ : X → Y` an equivariant injective homomorphism, `κ : X₀ → X` injective with
image containing the `Γ`-fixed points, `ι : G → Y` injective with `Γ`-fixed image-values, and
`τ ∘ κ = ι ∘ φ`.  Then `φ` is injective and `G/φ(X₀) ↪ Y/τ(X)`; so `G/φ(X₀)` is finitely generated
as soon as `Y/τ(X)` is. -/
theorem fg_quotient_of_equivariant {Γ X Y G X₀ : Type*} [Monoid Γ] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup G] [AddCommGroup X₀] [DistribMulAction Γ X] [DistribMulAction Γ Y]
    (τ : X →+ Y) (hτinj : Function.Injective τ) (hτeq : ∀ (σ : Γ) (x : X), τ (σ • x) = σ • τ x)
    (κ : X₀ →+ X) (hκ : Function.Injective κ) (hκfix : ∀ x : X, (∀ σ : Γ, σ • x = x) → x ∈ κ.range)
    (ι : G →+ Y) (hι : Function.Injective ι) (hιfix : ∀ (g : G) (σ : Γ), σ • ι g = ι g)
    (φ : X₀ →+ G) (hcomm : ∀ x₀, τ (κ x₀) = ι (φ x₀))
    (hY : AddGroup.FG (Y ⧸ τ.range)) :
    Function.Injective φ ∧ AddGroup.FG (G ⧸ φ.range) := by
  refine ⟨fun a b h => hκ (hτinj ?_), ?_⟩
  · rw [hcomm, hcomm, h]
  · let q : G ⧸ φ.range →+ Y ⧸ τ.range :=
      QuotientAddGroup.map φ.range τ.range ι (by
        rintro _ ⟨x₀, rfl⟩
        exact ⟨κ x₀, (hcomm x₀)⟩)
    refine addGroup_fg_of_injective q ?_ hY
    rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    have : ι g ∈ τ.range := by
      simpa [q, QuotientAddGroup.eq_zero_iff] using hg
    obtain ⟨x, hx⟩ := this
    have hfix : ∀ σ : Γ, σ • x = x := fun σ =>
      hτinj (by rw [hτeq, hx, hιfix])
    obtain ⟨x₀, rfl⟩ := hκfix x hfix
    have : g = φ x₀ := hι (by rw [← hcomm, hx])
    rw [QuotientAddGroup.eq_zero_iff, this]
    exact ⟨x₀, rfl⟩

/-- Variant: `G` itself is finitely generated if `X₀` is. -/
theorem fg_of_equivariant {Γ X Y G X₀ : Type*} [Monoid Γ] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup G] [AddCommGroup X₀] [DistribMulAction Γ X] [DistribMulAction Γ Y]
    (τ : X →+ Y) (hτinj : Function.Injective τ) (hτeq : ∀ (σ : Γ) (x : X), τ (σ • x) = σ • τ x)
    (κ : X₀ →+ X) (hκfix : ∀ x : X, (∀ σ : Γ, σ • x = x) → x ∈ κ.range)
    (ι : G →+ Y) (hι : Function.Injective ι) (hιfix : ∀ (g : G) (σ : Γ), σ • ι g = ι g)
    (hX₀ : AddGroup.FG X₀) (hY : AddGroup.FG (Y ⧸ τ.range)) : AddGroup.FG G := by
  let N : AddSubgroup G := τ.range.comap ι
  have hq : AddGroup.FG (G ⧸ N) := by
    let q : G ⧸ N →+ Y ⧸ τ.range := QuotientAddGroup.map N τ.range ι (le_refl _)
    refine addGroup_fg_of_injective q ?_ hY
    rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    simpa [q, QuotientAddGroup.eq_zero_iff, N] using hg
  have hN : AddGroup.FG N := by
    have hfix : ∀ g : N, ∃ x : X, τ x = ι g := fun g => g.2
    choose f hf using hfix
    have hfixed : ∀ g : N, ∀ σ : Γ, σ • f g = f g := fun g σ =>
      hτinj (by rw [hτeq, hf, hιfix])
    have hmem : ∀ g : N, f g ∈ κ.range := fun g => hκfix _ (hfixed g)
    have fadd : ∀ a b : N, f (a + b) = f a + f b := fun a b =>
      hτinj (by rw [map_add, hf, hf, hf]; simp)
    let F : N →+ κ.range := AddMonoidHom.mk' (fun g => ⟨f g, hmem g⟩) fun a b => Subtype.ext (fadd a b)
    have hFinj : Function.Injective F := by
      intro a b h
      have : f a = f b := congrArg Subtype.val h
      apply Subtype.ext
      apply hι
      rw [← hf, ← hf, this]
    have : AddGroup.FG κ.range :=
      AddGroup.fg_of_surjective (f := κ.rangeRestrict) κ.rangeRestrict_surjective
    exact addGroup_fg_of_injective F hFinj this
  haveI : Module.Finite ℤ (AddSubgroup.toIntSubmodule N) := (Module.Finite.iff_addGroup_fg).2 hN
  haveI : Module.Finite ℤ (G ⧸ AddSubgroup.toIntSubmodule N) := (Module.Finite.iff_addGroup_fg).2 hq
  exact (Module.Finite.iff_addGroup_fg).1
    (Module.Finite.of_submodule_quotient (AddSubgroup.toIntSubmodule N))

end KLOS.Descent.E123

end
