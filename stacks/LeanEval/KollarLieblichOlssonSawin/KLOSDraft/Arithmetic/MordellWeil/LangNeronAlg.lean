module

public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Algebra for the Lang–Néron assembly (`LangNeron.lean`)

Finite generation of an abelian group `B` from: a finitely generated subgroup `P ≤ B` containing
`m • B`, and finiteness of `B[m]`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.LN

/-- If `m • B ⊆ P` with `P` finitely generated and `B[m]` finite, then `B` is finitely generated. -/
theorem addGroup_fg_of_nsmul_le {B : Type*} [AddCommGroup B] (m : ℕ) (hm : 0 < m)
    (hfin : Finite {x : B // m • x = 0}) (P : AddSubgroup B) (hP : AddGroup.FG P)
    (hle : ∀ b : B, m • b ∈ P) : AddGroup.FG B := by
  classical
  let f : B →+ B := nsmulAddMonoidHom m
  have hrange : f.range ≤ P := by rintro _ ⟨b, rfl⟩; exact hle b
  have h1 : Module.Finite ℤ P := (Module.Finite.iff_addGroup_fg).2 hP
  have h2 : Module.Finite ℤ f.range := by
    have : Module.Finite ℤ (AddSubgroup.toIntSubmodule f.range) := by
      haveI : IsNoetherian ℤ P := inferInstance
      have := Module.Finite.of_injective
        (R := ℤ) (N := P) ((AddSubgroup.inclusion hrange).toIntLinearMap) (AddSubgroup.inclusion_injective hrange)
      exact this
    exact this
  let g : B →ₗ[ℤ] B := f.toIntLinearMap
  haveI : Finite (LinearMap.ker g) := by
    refine @Finite.of_equiv _ _ hfin ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  haveI : Module.Finite ℤ (LinearMap.ker g) := Module.Finite.of_finite
  haveI : Module.Finite ℤ (LinearMap.range g) := h2
  haveI : Module.Finite ℤ (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (g.quotKerEquivRange).symm
  have : Module.Finite ℤ B := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  exact (Module.Finite.iff_addGroup_fg).1 this

/-- Extension of finitely generated abelian groups. -/
theorem addGroup_fg_of_sub_quot {G : Type*} [AddCommGroup G] (R : AddSubgroup G)
    (hR : AddGroup.FG R) (hq : AddGroup.FG (G ⧸ R)) : AddGroup.FG G := by
  haveI : Module.Finite ℤ (AddSubgroup.toIntSubmodule R) := (Module.Finite.iff_addGroup_fg).2 hR
  haveI : Module.Finite ℤ (G ⧸ AddSubgroup.toIntSubmodule R) := (Module.Finite.iff_addGroup_fg).2 hq
  exact (Module.Finite.iff_addGroup_fg).1 (Module.Finite.of_submodule_quotient (AddSubgroup.toIntSubmodule R))

/-- The range of a homomorphism out of a finitely generated group is finitely generated. -/
theorem addGroup_fg_range {H G : Type*} [AddCommGroup H] [AddCommGroup G] (φ : H →+ G)
    (h : AddGroup.FG H) : AddGroup.FG φ.range :=
  AddGroup.fg_of_surjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective

/-- Finite generation transfers along an additive equivalence. -/
theorem addGroup_fg_of_equiv {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H)
    (h : AddGroup.FG G) : AddGroup.FG H :=
  AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective

end KLOS.MordellWeil.LN

end
