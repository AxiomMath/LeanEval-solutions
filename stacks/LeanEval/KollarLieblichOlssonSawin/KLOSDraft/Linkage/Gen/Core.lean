module

public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing

set_option maxSynthPendingDepth 3

/-!
# Generation of `L^m` by sections vanishing on a closed subscheme (Stacks 0FD5, generation half)

`KLOS.Gen.exists_section_vanishing_nonvanishing`: for `f : X ⟶ Spec k` proper, `L` ample and `I` an
ideal sheaf, for `m ≫ 0` and `x ∉ V(I)` some global section of `L^m` vanishes on `V(I)` and does
not vanish at `x`.  Used by `generation_off_pair` and `serre_generated`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Gen

theorem exists_section_vanishing_nonvanishing {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsProper f] (I : X.IdealSheafData) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ x : X, x ∉ I.support →
      ∃ s : Γ(tensorPowModule X L (m : ℤ), ⊤),
        pullbackGlobalSections I.subschemeι (tensorPowModule X L (m : ℤ)) s = 0 ∧
          x ∈ nonvanishingLocus (tensorPowModule X L (m : ℤ)) s := by
  obtain ⟨n₀, h⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport k f I L hL
  refine ⟨n₀.toNat, fun m hm x hx => ?_⟩
  have hn : n₀ ≤ (m : ℤ) := by have := Int.self_le_toNat n₀; omega
  obtain ⟨s, hxs⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L (m : ℤ))
    (fun s : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I L (m : ℤ) =>
      show Γ(tensorPowModule X L (m : ℤ), ⊤) from
        (s : Stacks.Bertini.globalSections k f (tensorPowModule X L (m : ℤ)))) x (h (m : ℤ) hn x hx)
  exact ⟨show Γ(tensorPowModule X L (m : ℤ), ⊤) from
    (s : Stacks.Bertini.globalSections k f (tensorPowModule X L (m : ℤ))), s.2, hxs⟩

end KLOS.Gen

end
