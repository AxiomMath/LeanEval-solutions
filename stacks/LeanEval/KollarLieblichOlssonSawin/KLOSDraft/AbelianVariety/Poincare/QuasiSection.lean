module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Image
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Tensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareFactor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.QuasiInverse

set_option maxSynthPendingDepth 3

/-!
# Quasi-sections, quasi-retractions and quasi-regularity of endomorphisms

The geometric glue of `Poincare/Semisimple.lean` that does not depend on `AbHom.finite_int`:
the rings `End' A`, `EndQ A`, `exists_quasiSection`, `exists_quasiRetraction`,
`End'.exists_quasiRegular`.  Split out so that `PoincareSection` avoids the sorried
`AbHom.finite_int` chain.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-! ### Bilinear API for composition -/

section Comp
variable {A B C D : Ob L} [GrpObj A] [GrpObj B] [GrpObj C] [GrpObj D]
    [IsCommMonObj B] [IsCommMonObj C] [IsCommMonObj D]

theorem AbHom.comp_assoc (f : AbHom A B) (g : AbHom B C) (h : AbHom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply AbHom.ext; simp

@[simp] theorem AbHom.toHom_id [IsCommMonObj A] : (AbHom.id A).toHom = 𝟙 A := rfl

theorem AbHom.id_comp [IsCommMonObj A] (f : AbHom A B) : (AbHom.id A).comp f = f := by
  apply AbHom.ext; simp

theorem AbHom.comp_id (f : AbHom A B) : f.comp (AbHom.id B) = f := by
  apply AbHom.ext; simp

theorem AbHom.comp_zero (f : AbHom A B) : f.comp (0 : AbHom B C) = 0 :=
  (AddMonoidHom.mk' (fun g : AbHom B C => f.comp g) (AbHom.comp_add f)).map_zero

theorem AbHom.zero_comp (g : AbHom B C) : (0 : AbHom A B).comp g = 0 :=
  (AddMonoidHom.mk' (fun f : AbHom A B => f.comp g) (fun f f' => AbHom.add_comp f f' g)).map_zero

theorem AbHom.comp_zsmul (f : AbHom A B) (n : ℤ) (g : AbHom B C) :
    f.comp (n • g) = n • f.comp g :=
  map_zsmul (AddMonoidHom.mk' (fun g : AbHom B C => f.comp g) (AbHom.comp_add f)) n g

theorem AbHom.zsmul_comp (f : AbHom A B) (n : ℤ) (g : AbHom B C) :
    (n • f).comp g = n • f.comp g :=
  map_zsmul (AddMonoidHom.mk' (fun f : AbHom A B => f.comp g) (fun f f' => AbHom.add_comp f f' g))
    n f

end Comp

/-! ### The rings `End' A` and `EndQ A` -/

section Ring
variable (A : Ob L) [GrpObj A] [IsCommMonObj A]

/-- `End(A)` as a type synonym carrying the ring structure (composition = multiplication,
`(f * g)(x) = f(g(x))`). -/
def End' (A : Ob L) [GrpObj A] [IsCommMonObj A] : Type u := AbHom A A

instance : AddCommGroup (End' A) := inferInstanceAs (AddCommGroup (AbHom A A))

instance : Ring (End' A) :=
  { (inferInstance : AddCommGroup (End' A)) with
    mul := fun f g => (show AbHom A A from g).comp (show AbHom A A from f)
    one := AbHom.id A
    left_distrib := fun f g h => AbHom.add_comp _ _ _
    right_distrib := fun f g h => AbHom.comp_add _ _ _
    zero_mul := fun f => AbHom.comp_zero _
    mul_zero := fun f => AbHom.zero_comp _
    mul_assoc := fun f g h => (AbHom.comp_assoc _ _ _).symm
    one_mul := fun f => AbHom.comp_id _
    mul_one := fun f => AbHom.id_comp _ }

/-- The rational endomorphism algebra `End⁰(A) = ℚ ⊗ End(A)`. -/
abbrev EndQ (A : Ob L) [GrpObj A] [IsCommMonObj A] : Type u := TensorProduct ℤ ℚ (End' A)

end Ring

section Inputs

/-- **Input (AV-B B4).** An isogeny `φ : A ⟶ B` has a quasi-inverse `ψ : B ⟶ A`:
`φ ≫ ψ = [n]` and `ψ ≫ φ = [n]` for some `n ≠ 0`. -/
theorem exists_quasiInverse [CharZero L] {A B : Ob L} [GrpObj A] [GrpObj B]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B) [IsIsogeny φ] :
    ∃ (ψ : B ⟶ A) (_ : IsMonHom ψ) (n : ℤ), n ≠ 0 ∧ φ ≫ ψ = mulN A n ∧ ψ ≫ φ = mulN B n :=
  exists_quasiInverse_of_charZero φ

/-- Image factorization of a homomorphism of abelian varieties (AV-B B1, `exists_image`),
with commutative image. -/
theorem exists_image_comm [IsAlgClosed L] [CharZero L] {A B : Ob L} [GrpObj A] [IsCommMonObj A]
    [GrpObj B] [IsCommMonObj B] [IsAbelianVariety L A] [IsAbelianVariety L B] (f : A ⟶ B)
    [IsMonHom f] :
    ∃ (D : Ob L) (_ : GrpObj D) (_ : IsCommMonObj D) (_ : IsAbelianVariety L D) (d : D ⟶ B)
      (_ : IsMonHom d) (f₀ : A ⟶ D) (_ : IsMonHom f₀),
      IsClosedImmersion d.left ∧ Function.Surjective f₀.left ∧ f₀ ≫ d = f := by
  obtain ⟨D, _, hD, p, i, _, _, hp, hi, h⟩ := exists_image A B f
  haveI : IsProper D.hom := hD.toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral D.hom := hD.toGeometricallyIntegral
  exact ⟨D, inferInstance, isCommMonObj_of_isProper_of_geometricallyIntegral D, hD, i,
    inferInstance, p, inferInstance, hi, hp, h⟩

/-- **Input (AV-B A5 + dimension count).** For a surjective homomorphism `f₀ : A ⟶ D` of abelian
varieties, `C = (ker f₀)⁰_red ↪ A` is an abelian subvariety killed by `f₀`, and for every
complementary abelian subvariety `C'` (i.e. `C × C' → A` an isogeny) the map `C' → D` is an
isogeny (`dim C' = dim A - dim C = dim D`, surjective). -/
theorem exists_kernel_component [IsAlgClosed L] [CharZero L] {A D : Ob L} [GrpObj A]
    [IsCommMonObj A] [GrpObj D] [IsCommMonObj D] [IsAbelianVariety L A] [IsAbelianVariety L D]
    (f₀ : A ⟶ D) [IsMonHom f₀] (hs : Function.Surjective f₀.left) :
    ∃ (C : Ob L) (_ : GrpObj C) (_ : IsAbelianVariety L C) (c : C ⟶ A) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧ c ≫ f₀ = 1 ∧
      ∀ (C' : Ob L) [GrpObj C'] [IsAbelianVariety L C'] (c' : C' ⟶ A) [IsMonHom c'],
        IsClosedImmersion c'.left → IsIsogeny (sumHom_poincare c c') → IsIsogeny (c' ≫ f₀) := by
  obtain ⟨K0, _, _, _, j, _, hj, hjf, hmax⟩ := exists_maxKilled A f₀
  refine ⟨K0, inferInstance, inferInstance, j, inferInstance, hj, hjf, ?_⟩
  intro C' _ _ c' _ hc' hiso
  haveI : IsProper C'.hom := (inferInstance : IsAbelianVariety L C').toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral C'.hom := (inferInstance : IsAbelianVariety L C').toGeometricallyIntegral
  haveI : IsCommMonObj C' := isCommMonObj_of_isProper_of_geometricallyIntegral C'
  have hfin := finite_ker_of_complement A f₀ K0 j hj hjf hmax C' c' hc'
  have hsurj : Function.Surjective (c' ≫ f₀).left := by
    intro d
    obtain ⟨a, ha⟩ := hs d
    obtain ⟨z, hz⟩ := (IsIsogeny.surjective (φ := sumHom_poincare j c')) a
    refine ⟨(CartesianMonoidalCategory.snd K0 C').left z, ?_⟩
    have e : sumHom_poincare j c' ≫ f₀ = CartesianMonoidalCategory.snd K0 C' ≫ c' ≫ f₀ := by
      rw [sumHom_poincare, MonObj.mul_comp, Category.assoc, hjf, comp_one, _root_.one_mul, Category.assoc]
    have := congrArg (fun m : K0 ⊗ C' ⟶ D => m.left z) e
    show f₀.left (c'.left ((CartesianMonoidalCategory.snd K0 C').left z)) = d
    exact this.symm.trans (show f₀.left ((sumHom_poincare j c').left z) = d by rw [hz, ha])
  exact { (inferInstance : IsMonHom (c' ≫ f₀)) with surjective := hsurj, finite_ker := hfin }

end Inputs

/-! ### Geometric glue: quasi-sections and quasi-retractions from C1 -/

section Glue
variable [IsAlgClosed L] [CharZero L]

/-- A surjective homomorphism of abelian varieties has a quasi-section: an abelian subvariety
`C' ↪ A` mapping isogenously onto the target (C1 applied to the kernel component). -/
theorem exists_quasiSection {A D : Ob L} [GrpObj A] [IsCommMonObj A] [GrpObj D] [IsCommMonObj D]
    [IsAbelianVariety L A] [IsAbelianVariety L D] (f₀ : A ⟶ D) [IsMonHom f₀]
    (hs : Function.Surjective f₀.left) :
    ∃ (C' : Ob L) (_ : GrpObj C') (_ : IsAbelianVariety L C') (c' : C' ⟶ A) (_ : IsMonHom c'),
      IsIsogeny (c' ≫ f₀) := by
  obtain ⟨C, _, _, c, _, hc, -, hK⟩ := exists_kernel_component f₀ hs
  obtain ⟨C', _, _, c', _, hc', hiso⟩ := exists_complement A C c hc
  exact ⟨C', inferInstance, inferInstance, c', inferInstance, hK C' c' hc' hiso⟩

/-- An abelian subvariety `d : D ↪ A` has a quasi-retraction `ρ : A ⟶ D`, `d ≫ ρ = [N]`, `N ≠ 0`
(C1 and a quasi-inverse of `D × D' → A`). -/
theorem exists_quasiRetraction {A D : Ob L} [GrpObj A] [IsCommMonObj A] [GrpObj D]
    [IsAbelianVariety L A] [IsAbelianVariety L D] (d : D ⟶ A) [IsMonHom d]
    (hd : IsClosedImmersion d.left) :
    ∃ (ρ : A ⟶ D) (_ : IsMonHom ρ) (N : ℤ), N ≠ 0 ∧ d ≫ ρ = mulN D N := by
  obtain ⟨D', _, _, j, _, hj, hiso⟩ := exists_complement A D d hd
  haveI := hiso
  obtain ⟨ψ, _, n, hn, h1, -⟩ := exists_quasiInverse (sumHom_poincare d j)
  refine ⟨ψ ≫ CartesianMonoidalCategory.fst D D', inferInstance, n, hn, ?_⟩
  set i1 : D ⟶ D ⊗ D' := CartesianMonoidalCategory.lift (𝟙 D) 1 with hi1
  have hi1t : i1 ≫ sumHom_poincare d j = d := by
    unfold sumHom_poincare
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, hi1, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, Category.id_comp, MonObj.one_comp, _root_.mul_one]
  have hfst : mulN (D ⊗ D') n ≫ CartesianMonoidalCategory.fst D D' =
      CartesianMonoidalCategory.fst D D' ≫ mulN D n := by
    unfold mulN
    rw [GrpObj.zpow_comp, GrpObj.comp_zpow, Category.comp_id, Category.id_comp]
  calc d ≫ ψ ≫ CartesianMonoidalCategory.fst D D'
      = (i1 ≫ sumHom_poincare d j) ≫ ψ ≫ CartesianMonoidalCategory.fst D D' := by rw [hi1t]
    _ = i1 ≫ (sumHom_poincare d j ≫ ψ) ≫ CartesianMonoidalCategory.fst D D' := by simp only [Category.assoc]
    _ = mulN D n := by
        rw [h1, hfst, ← Category.assoc, hi1, CartesianMonoidalCategory.lift_fst, Category.id_comp]

end Glue

/-! ### Quasi-regularity of endomorphisms -/

section Regular

/-- The algebraic core: if `f = f₀ ≫ d`, `d ≫ ρ = [N]` and `u ≫ f₀ = [m]` then
`f ≫ (ρ ≫ u) ≫ f = [N m] • f`. -/
theorem quasiRegular_core {A D : Ob L} [GrpObj A] [IsCommMonObj A] [GrpObj D] [IsCommMonObj D]
    (f₀ : AbHom A D) (d u : AbHom D A) (ρ : AbHom A D) (N m : ℤ)
    (hρ : d.comp ρ = mulHom D N) (hu : u.comp f₀ = mulHom D m) :
    (f₀.comp d).comp ((ρ.comp u).comp (f₀.comp d)) = (N * m) • (f₀.comp d) := by
  calc (f₀.comp d).comp ((ρ.comp u).comp (f₀.comp d))
      = f₀.comp ((d.comp ρ).comp ((u.comp f₀).comp d)) := by simp only [AbHom.comp_assoc]
    _ = f₀.comp ((mulHom D N).comp ((mulHom D m).comp d)) := by rw [hρ, hu]
    _ = (N * m) • (f₀.comp d) := by
        rw [AbHom.mulHom_comp, AbHom.mulHom_comp, AbHom.comp_zsmul, AbHom.comp_zsmul, smul_smul]

variable [IsAlgClosed L] [CharZero L] (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- **Every endomorphism is quasi-regular** (consequence of C1): `f g f = N • f` for some
`g ∈ End(A)`, `N ≠ 0`. -/
theorem End'.exists_quasiRegular (f : End' A) :
    ∃ g : End' A, ∃ n : ℤ, n ≠ 0 ∧ f * g * f = n • f := by
  let fA : AbHom A A := f
  haveI := fA.isMonHom
  obtain ⟨D, _, _, _, d, _, f₀, _, hd, hs, hf⟩ := exists_image_comm fA.toHom
  obtain ⟨C', _, _, c', _, hiso⟩ := exists_quasiSection f₀ hs
  obtain ⟨h, _, m, hm, -, h2⟩ := exists_quasiInverse (c' ≫ f₀)
  obtain ⟨ρ, _, N, hN, hρ⟩ := exists_quasiRetraction d hd
  have hρ' : (AbHom.mk' d).comp (AbHom.mk' ρ) = mulHom D N :=
    AbHom.ext (by rw [toHom_mulHom]; exact hρ)
  have hu' : (AbHom.mk' (h ≫ c')).comp (AbHom.mk' f₀) = mulHom D m :=
    AbHom.ext (by rw [toHom_mulHom, AbHom.toHom_comp]; exact (Category.assoc _ _ _).trans h2)
  have hf' : fA = (AbHom.mk' f₀).comp (AbHom.mk' d) := AbHom.ext hf.symm
  refine ⟨((AbHom.mk' ρ).comp (AbHom.mk' (h ≫ c')) : AbHom A A), N * m, mul_ne_zero hN hm, ?_⟩
  show fA.comp (((AbHom.mk' ρ).comp (AbHom.mk' (h ≫ c'))).comp fA) = (N * m) • fA
  rw [hf']
  exact quasiRegular_core (AbHom.mk' f₀) (AbHom.mk' d) (AbHom.mk' (h ≫ c')) (AbHom.mk' ρ) N m
    hρ' hu'

end Regular

end KLOS.AV

end
