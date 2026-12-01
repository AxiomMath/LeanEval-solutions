module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FibreRigidity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareInput
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FiniteNear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel

set_option maxSynthPendingDepth 3

/-!
# Factoring a homomorphism `B ×ₖ U ⟶ 𝒥` through an abelian subvariety of `B` (up to a multiple)

Let `k` be algebraically closed of characteristic zero, `U` an integral separated `k`-scheme of
finite type with a `k`-point `u₀`, `B` an abelian variety and `Σ : B ×ₖ U ⟶ 𝒥` a homomorphism of
`U`-group schemes into an abelian scheme.  Poincaré reducibility for the fibre map
`Σ_{u₀} : B ⟶ 𝒥_{u₀}` gives an abelian subvariety `i : C ↪ B` and `p : B ⟶ C` with
`Σ ∘ (i p)_U = d • Σ`, by the rigidity lemma (a homomorphism `B_U ⟶ 𝒥` vanishing on the fibre
over `u₀` vanishes).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

namespace KLOS.AV

section HomAlg

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (X G : C) [GrpObj X] [GrpObj G] [IsCommMonObj G]

/-- Homomorphisms `X ⟶ G` into a commutative group object form a subgroup of `Hom(X, G)`. -/
def monHomSubgroup : Subgroup (X ⟶ G) where
  carrier := {f | IsMonHom f}
  mul_mem' {f g} hf hg := by
    haveI : IsMonHom f := hf
    haveI : IsMonHom g := hg
    exact Stacks.Groupoids.isMonHom_mul f g
  one_mem' := by
    show IsMonHom (1 : X ⟶ G)
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  inv_mem' {f} hf := by
    haveI : IsMonHom f := hf
    show IsMonHom f⁻¹
    infer_instance

theorem isMonHom_mul' (f g : X ⟶ G) [IsMonHom f] [IsMonHom g] : IsMonHom (f * g) :=
  (monHomSubgroup X G).mul_mem (show IsMonHom f from ‹_›) (show IsMonHom g from ‹_›)

theorem isMonHom_pow' (f : X ⟶ G) [IsMonHom f] (n : ℕ) : IsMonHom (f ^ n) :=
  (monHomSubgroup X G).pow_mem (show IsMonHom f from ‹_›) n

end HomAlg

section FibreAlg

variable {k : Type u} [Field k] {U : Over (Spec (.of k))} (u₀ : Spec (.of k) ⟶ U.left)
  (hu : u₀ ≫ U.hom = 𝟙 _) {B B' : Over (Spec (.of k))} [GrpObj B] [GrpObj B']
  {𝒥 : Over U.left} [GrpObj 𝒥]

theorem fibreHom_mul (σ₁ σ₂ : (Over.pullback U.hom).obj B ⟶ 𝒥) :
    fibreHom u₀ hu (σ₁ * σ₂) = fibreHom u₀ hu σ₁ * fibreHom u₀ hu σ₂ := by
  unfold fibreHom
  rw [Functor.map_mul, MonObj.comp_mul]

theorem fibreHom_inv (σ : (Over.pullback U.hom).obj B ⟶ 𝒥) :
    fibreHom u₀ hu σ⁻¹ = (fibreHom u₀ hu σ)⁻¹ := by
  unfold fibreHom
  rw [Functor.map_inv', GrpObj.comp_inv]

theorem fibreHom_pow (σ : (Over.pullback U.hom).obj B ⟶ 𝒥) (n : ℕ) :
    fibreHom u₀ hu (σ ^ n) = (fibreHom u₀ hu σ) ^ n := by
  induction n with
  | zero =>
    unfold fibreHom
    rw [pow_zero, pow_zero, Functor.map_one, MonObj.comp_one]
  | succ n ih => rw [pow_succ, fibreHom_mul, ih, pow_succ]

theorem fibreHom_comp (ε : B' ⟶ B) (σ : (Over.pullback U.hom).obj B ⟶ 𝒥) :
    fibreHom u₀ hu ((Over.pullback U.hom).map ε ≫ σ) = ε ≫ fibreHom u₀ hu σ := by
  unfold fibreHom
  have h := fibreComp_naturality u₀ hu ε
  have h2 : (Over.pullback u₀).map ((Over.pullback U.hom).map ε) =
      (fibreComp U.hom u₀ hu B' ≫ ε) ≫ inv (fibreComp U.hom u₀ hu B) := by
    rw [← h]; simp
  rw [Functor.map_comp, ← Category.assoc, h2]
  simp

theorem map_comp_eq_pow [IsCommMonObj 𝒥] [IsProper B.hom] [GeometricallyIntegral B.hom]
    [GeometricallyIntegral U.hom] [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
    [IsSeparated 𝒥.hom] (sg : (Over.pullback U.hom).obj B ⟶ 𝒥) [IsMonHom sg]
    (ε : B ⟶ B) [IsMonHom ε] (d : ℕ)
    (hε : ε ≫ fibreHom u₀ hu sg = (fibreHom u₀ hu sg) ^ d) :
    (Over.pullback U.hom).map ε ≫ sg = sg ^ d := by
  haveI : IsMonHom ((Over.pullback U.hom).map ε) := inferInstance
  haveI : IsMonHom ((Over.pullback U.hom).map ε ≫ sg) := inferInstance
  haveI : IsMonHom (sg ^ d) := isMonHom_pow' _ _ sg d
  haveI : IsMonHom (((Over.pullback U.hom).map ε ≫ sg) * (sg ^ d)⁻¹) :=
    isMonHom_mul' _ _ _ _
  have h1 := eq_one_of_fibreHom_eq_one u₀ hu (((Over.pullback U.hom).map ε ≫ sg) * (sg ^ d)⁻¹) (by
    rw [fibreHom_mul, fibreHom_inv, fibreHom_pow, fibreHom_comp, hε, mul_inv_cancel])
  exact mul_inv_eq_one.mp h1

end FibreAlg

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {U : Over (Spec (.of k))}
  (u₀ : Spec (.of k) ⟶ U.left) (hu : u₀ ≫ U.hom = 𝟙 _)

include u₀ hu in
/-- **Factoring through an abelian subvariety.** -/
theorem exists_constant_factor [IsSeparated U.hom] [GeometricallyIntegral U.hom]
    [LocallyOfFiniteType U.hom] {B : Over (Spec (.of k))} [GrpObj B] [IsAbelianVariety k B]
    {𝒥 : Over U.left} [GrpObj 𝒥] [IsCommMonObj 𝒥] [IsProper 𝒥.hom]
    (sg : (Over.pullback U.hom).obj B ⟶ 𝒥) (hsg : IsMonHom sg) :
    ∃ (C : Over (Spec (.of k))) (_ : GrpObj C) (_ : IsAbelianVariety k C) (i : C ⟶ B)
      (p : B ⟶ C) (_ : IsMonHom i) (_ : IsMonHom p) (d : ℕ), 0 < d ∧
      (Over.pullback U.hom).map p ≫ (Over.pullback U.hom).map i ≫ sg = sg ^ d ∧
      ∃ W : U.left.Opens, Nonempty W ∧
        IsFinite (((Over.pullback U.hom).map i ≫ sg).left ∣_ (𝒥.hom ⁻¹ᵁ W)) := by
  haveI := hsg
  haveI : IsSeparated 𝒥.hom := inferInstance
  haveI : GeometricallyIntegral B.hom := inferInstance
  haveI : IsProper B.hom := inferInstance
  haveI : IsSeparated ((Over.pullback u₀).obj 𝒥).hom :=
    inferInstanceAs (IsSeparated (pullback.snd 𝒥.hom u₀))
  haveI : LocallyOfFiniteType ((Over.pullback u₀).obj 𝒥).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd 𝒥.hom u₀))
  haveI hf : IsMonHom (fibreHom u₀ hu sg) := by unfold fibreHom; infer_instance
  obtain ⟨C, gC, hC, i, p, hi, hp, d, hd, hcl, hpf, hker⟩ :=
    exists_poincare_factor (fibreHom u₀ hu sg)
  refine ⟨C, gC, hC, i, p, hi, hp, d, hd, ?_, ?_⟩
  · rw [← Functor.map_comp_assoc]
    exact map_comp_eq_pow u₀ hu sg (p ≫ i) d (by rwa [Category.assoc])
  · haveI : IsProper C.hom := inferInstance
    have hfin : IsFinite (i ≫ fibreHom u₀ hu sg).left :=
      isFinite_left_of_finite_ker _ hker
    refine exists_isFinite_near u₀ hu _ ?_
    rw [fibreHom_comp]
    exact hfin

end Main

end KLOS.AV

end
