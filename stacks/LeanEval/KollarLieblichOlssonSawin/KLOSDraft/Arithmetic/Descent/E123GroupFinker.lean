module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Group

set_option maxSynthPendingDepth 3

/-!
# E3 (finite-kernel form): `fg_of_equivariant_finker`

Variant of `fg_of_equivariant` in which `τ` is only assumed to have finite kernel
(and `G` has finite `n`-torsion for all `n > 0`).
-/

@[expose] public noncomputable section

namespace KLOS.Descent.E123

/-- A group with a homomorphism to a finitely generated group with finite kernel is f.g. -/
theorem addGroup_fg_of_finite_ker {N H : Type*} [AddCommGroup N] [AddCommGroup H] (Φ : N →+ H)
    (hk : Finite Φ.ker) (hH : AddGroup.FG H) : AddGroup.FG N := by
  have hq : AddGroup.FG (N ⧸ Φ.ker) :=
    addGroup_fg_of_injective (QuotientAddGroup.kerLift Φ) (QuotientAddGroup.kerLift_injective Φ) hH
  haveI : Module.Finite ℤ (AddSubgroup.toIntSubmodule Φ.ker) := by
    haveI : Finite (AddSubgroup.toIntSubmodule Φ.ker) := hk
    exact Module.Finite.of_finite
  haveI : Module.Finite ℤ (N ⧸ AddSubgroup.toIntSubmodule Φ.ker) :=
    (Module.Finite.iff_addGroup_fg).2 hq
  exact (Module.Finite.iff_addGroup_fg).1
    (Module.Finite.of_submodule_quotient (AddSubgroup.toIntSubmodule Φ.ker))

/-- **Galois bookkeeping, finite-kernel form.** As `fg_of_equivariant`, but `τ` only has finite
kernel, provided the `n`-torsion of `G` is finite for every `n > 0`. -/
theorem fg_of_equivariant_finker {Γ X Y G X₀ : Type*} [Monoid Γ] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup G] [AddCommGroup X₀] [DistribMulAction Γ X] [DistribMulAction Γ Y]
    (τ : X →+ Y) (hker : Finite τ.ker) (hτeq : ∀ (σ : Γ) (x : X), τ (σ • x) = σ • τ x)
    (κ : X₀ →+ X) (hκfix : ∀ x : X, (∀ σ : Γ, σ • x = x) → x ∈ κ.range)
    (ι : G →+ Y) (hι : Function.Injective ι) (hιfix : ∀ (g : G) (σ : Γ), σ • ι g = ι g)
    (hGtors : ∀ n : ℕ, 0 < n → Finite {g : G // n • g = 0})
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
    let c : ℕ := Nat.card τ.ker
    have hcpos : 0 < c := Nat.card_pos
    have hc : ∀ k : X, τ k = 0 → c • k = 0 := by
      intro k hk
      have := card_nsmul_eq_zero' (G := τ.ker) (x := ⟨k, hk⟩)
      exact congrArg Subtype.val this
    have hex : ∀ g : N, ∃ x : X, τ x = ι g := fun g => g.2
    choose f hf using hex
    have hfixed : ∀ (g : N) (σ : Γ), σ • (c • f g) = c • f g := by
      intro g σ
      have h1 := hc (σ • f g - f g) (by rw [map_sub, hτeq, hf, hιfix, sub_self])
      have h2 : σ • (c • f g) = c • (σ • f g) :=
        (smul_comm σ c (f g))
      rw [h2]
      rw [nsmul_sub, sub_eq_zero] at h1
      exact h1
    have fadd : ∀ a b : N, c • f (a + b) = c • f a + c • f b := by
      intro a b
      have h1 := hc (f (a + b) - f a - f b) (by
        rw [map_sub, map_sub, hf, hf, hf]; simp)
      rw [nsmul_sub, nsmul_sub, sub_eq_zero, sub_eq_iff_eq_add] at h1
      rw [h1, add_comm]
    let Φ : N →+ κ.range :=
      AddMonoidHom.mk' (fun g => ⟨c • f g, hκfix _ (hfixed g)⟩)
        fun a b => Subtype.ext (fadd a b)
    have hfg : AddGroup.FG κ.range :=
      AddGroup.fg_of_surjective (f := κ.rangeRestrict) κ.rangeRestrict_surjective
    refine addGroup_fg_of_finite_ker Φ ?_ hfg
    haveI := hGtors c hcpos
    refine Finite.of_injective (fun g : Φ.ker => (⟨g.1.1, ?_⟩ : {g : G // c • g = 0})) ?_
    · have h0 : c • f g.1 = 0 := congrArg Subtype.val g.2
      have : ι (c • g.1.1) = 0 := by
        rw [map_nsmul, ← hf g.1, ← map_nsmul, h0, map_zero]
      exact hι (by rw [this, map_zero])
    · intro a b h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  haveI : Module.Finite ℤ (AddSubgroup.toIntSubmodule N) := (Module.Finite.iff_addGroup_fg).2 hN
  haveI : Module.Finite ℤ (G ⧸ AddSubgroup.toIntSubmodule N) := (Module.Finite.iff_addGroup_fg).2 hq
  exact (Module.Finite.iff_addGroup_fg).1
    (Module.Finite.of_submodule_quotient (AddSubgroup.toIntSubmodule N))

end KLOS.Descent.E123

end
