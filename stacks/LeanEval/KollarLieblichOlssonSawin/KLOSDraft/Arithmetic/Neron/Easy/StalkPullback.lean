module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.Frame

set_option maxSynthPendingDepth 3

/-!
# Stalks of pullbacks along morphisms that are isomorphisms on stalks (helper for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace KLOS.Neron

theorem bijective_tmul_one {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] (hb : Function.Bijective (algebraMap R S)) :
    Function.Bijective (fun n : N => (1 : S) ⊗ₜ[R] n) := by
  let e : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) hb
  let φ : S ⊗[R] N ≃ₗ[R] N :=
    (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl R N)).trans (TensorProduct.lid R N)
  have : (fun n : N => (1 : S) ⊗ₜ[R] n) = φ.symm := by
    funext n
    apply φ.injective
    simp [φ]
  rw [this]
  exact φ.symm.bijective

variable {X Y : Scheme.{u}}

/-- If `p` is an isomorphism on the stalk at `x`, the pullback of stalk elements
`L_{p x} ⟶ (p^*L)_x` is bijective. -/
theorem bijective_pullbackStalk (p : X ⟶ Y) (L : Y.Modules) (x : X) [IsIso (p.stalkMap x)] :
    Function.Bijective (Stacks.Divisors.pullbackStalk p L x) := by
  letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  have hb : Function.Bijective (algebraMap (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x)) :=
    (ConcreteCategory.isIso_iff_bijective (p.stalkMap x)).1 inferInstance
  exact (Stacks.Divisors.pullbackStalkBaseChange p L x).symm.bijective.comp
    (bijective_tmul_one hb)

/-- Pulling back stalk elements commutes with specialization maps. -/
theorem stalkSpecializes_pullbackStalk (p : X ⟶ Y) (L : Y.Modules) {x₁ x₂ : X} (h : x₁ ⤳ x₂)
    (m : L.presheaf.stalk (p.base x₂)) :
    ((Scheme.Modules.pullback p).obj L).presheaf.stalkSpecializes h
        (Stacks.Divisors.pullbackStalk p L x₂ m) =
      Stacks.Divisors.pullbackStalk p L x₁
        (L.presheaf.stalkSpecializes (h.map p.base.hom.continuous) m) := by
  obtain ⟨V, hxV, a, rfl⟩ := L.presheaf.exists_germ_eq m
  have hx₁V : p.base x₁ ∈ V := (h.map p.base.hom.continuous).mem_open V.isOpen hxV
  rw [Stacks.Divisors.pullbackStalk_germ p L x₂ V hxV a,
    TopCat.Presheaf.germ_stalkSpecializes_apply _ (hy := hxV) (h.map p.base.hom.continuous),
    Stacks.Divisors.pullbackStalk_germ p L x₁ V hx₁V a]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ (U := p ⁻¹ᵁ V) (y := x₂) hxV h _

/-- **Descending a global frame of the pullback.** If `p` is an isomorphism on all stalks and
`n` is a global section of `p^*L` whose germs are stalk bases, then there are stalk bases
`back x` of `L` at `p x` whose pullbacks are the germs of `n`, compatible with
specialization. -/
theorem exists_back (p : X ⟶ Y) (L : Y.Modules) (hiso : ∀ x, IsIso (p.stalkMap x))
    (n : Γ((Scheme.Modules.pullback p).obj L, ⊤))
    (hn : ∀ x : X, Stacks.Divisors.IsStalkBasis (Scheme.Modules.pullback p |>.obj L) x
      (((Scheme.Modules.pullback p).obj L).presheaf.germ ⊤ x trivial n)) :
    ∃ back : ∀ x : X, L.presheaf.stalk (p.base x),
      (∀ x, Stacks.Divisors.IsStalkBasis L (p.base x) (back x)) ∧
      (∀ (x₁ x₂ : X) (h : x₁ ⤳ x₂),
        L.presheaf.stalkSpecializes (h.map p.base.hom.continuous) (back x₂) = back x₁) := by
  choose back hback using fun x : X =>
    (bijective_pullbackStalk p L x).2
      (((Scheme.Modules.pullback p).obj L).presheaf.germ ⊤ x trivial n)
  refine ⟨back, fun x => ?_, fun x₁ x₂ h => ?_⟩
  · have hφ : Function.Bijective (p.stalkMap x).hom :=
      (ConcreteCategory.isIso_iff_bijective (p.stalkMap x)).1 (hiso x)
    have hcomp : Function.Bijective
        (Stacks.Divisors.pullbackStalk p L x ∘ fun r : Y.presheaf.stalk (p.base x) => r • back x) := by
      have : (Stacks.Divisors.pullbackStalk p L x ∘ fun r : Y.presheaf.stalk (p.base x) => r • back x) =
          (fun s : X.presheaf.stalk x => s •
            ((Scheme.Modules.pullback p).obj L).presheaf.germ ⊤ x trivial n) ∘ (p.stalkMap x).hom := by
        funext r
        simp only [Function.comp]
        rw [Stacks.Divisors.pullbackStalk_smul, hback]
      rw [this]
      exact (hn x).comp hφ
    exact (Function.Bijective.of_comp_iff' (bijective_pullbackStalk p L x) _).1 hcomp
  · refine (bijective_pullbackStalk p L x₁).1 ?_
    calc Stacks.Divisors.pullbackStalk p L x₁
          (L.presheaf.stalkSpecializes (h.map p.base.hom.continuous) (back x₂))
        = ((Scheme.Modules.pullback p).obj L).presheaf.stalkSpecializes h
            (Stacks.Divisors.pullbackStalk p L x₂ (back x₂)) :=
          (stalkSpecializes_pullbackStalk p L h (back x₂)).symm
      _ = ((Scheme.Modules.pullback p).obj L).presheaf.stalkSpecializes h
            (((Scheme.Modules.pullback p).obj L).presheaf.germ ⊤ x₂ trivial n) := by
          rw [hback x₂]
      _ = ((Scheme.Modules.pullback p).obj L).presheaf.germ ⊤ x₁ trivial n :=
          TopCat.Presheaf.germ_stalkSpecializes_apply _ (U := ⊤) (y := x₂) trivial h _
      _ = Stacks.Divisors.pullbackStalk p L x₁ (back x₁) := (hback x₁).symm

end KLOS.Neron

end
