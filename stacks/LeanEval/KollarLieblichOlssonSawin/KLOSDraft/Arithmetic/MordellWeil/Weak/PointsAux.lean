module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.PointChart
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Fields of definition of points (auxiliary lemmas for `D3`, `D4`)

For a point `Q ∈ A(Kb)` (`Kb/K` algebraic), `Q` factors through an affine chart `Spec Γ(A, U)`
via a `K`-algebra map `φ : Γ(A, U) → Kb` with `Γ(A, U)` of finite type over `K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [GrpObj A] (Kb : Type u) [Field Kb]
  [Algebra K Kb]

/-- A chart for a `Kb`-point: an affine open `U` of `A` and a ring map `φ : Γ(A,U) → Kb` through
which the point factors. -/
structure PointChart (x : ptsOver K Kb ⟶ A) where
  U : A.left.Opens
  hU : IsAffineOpen U
  φ : Γ(A.left, U) ⟶ .of Kb
  fac : Spec.map φ ≫ hU.fromSpec = x.left

theorem nonempty_pointChart (x : ptsOver K Kb ⟶ A) : Nonempty (PointChart A Kb x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
    (x := x.left (IsLocalRing.closedPoint Kb)) (U := ⊤) trivial
  obtain ⟨φ, hφ⟩ := exists_chart_factor x.left hU hxU
  exact ⟨⟨U, hU, φ, hφ⟩⟩

theorem PointChart.comp {x : ptsOver K Kb ⟶ A} (c : PointChart A Kb x) :
    chartMap A.hom c.U ≫ c.φ = CommRingCat.ofHom (algebraMap K Kb) :=
  chartMap_comp A.hom (algebraMap K Kb) x.left (Over.w x) c.hU c.φ c.fac

theorem left_smul_eq (x : Pts A Kb) (g : Kb ≃ₐ[K] Kb) :
    (Additive.toMul (g • x)).left =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.toMul.left := rfl

theorem exists_finite_fixed_aux [IsAbelianVariety K A] [Algebra.IsAlgebraic K Kb] (Q : Pts A Kb) :
    ∃ E : IntermediateField K Kb, FiniteDimensional K E ∧ ∀ g ∈ E.fixingSubgroup, g • Q = Q := by
  obtain ⟨c⟩ := nonempty_pointChart A Kb Q.toMul
  letI : Algebra K Γ(A.left, c.U) := (chartMap A.hom c.U).hom.toAlgebra
  haveI : Algebra.FiniteType K Γ(A.left, c.U) := finiteType_chartMap A.hom c.hU
  let φa : Γ(A.left, c.U) →ₐ[K] Kb :=
    { c.φ.hom with
      commutes' := fun r => by
        have := congrArg (fun h => h.hom r) c.comp
        exact this }
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra K Γ(A.left, c.U)).FG)
  let S : Set Kb := φa '' (s : Set Γ(A.left, c.U))
  haveI : Finite S := (s.finite_toSet.image φa).to_subtype
  refine ⟨IntermediateField.adjoin K S, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  · intro g hg
    have hrange : ∀ b : Γ(A.left, c.U), φa b ∈ IntermediateField.adjoin K S := by
      intro b
      have hb : b ∈ Algebra.adjoin K (s : Set Γ(A.left, c.U)) := by rw [hs]; trivial
      have : φa b ∈ (Algebra.adjoin K (s : Set Γ(A.left, c.U))).map φa := ⟨b, hb, rfl⟩
      rw [← Algebra.adjoin_image] at this
      exact Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin K S hy) this
    have hfix : c.φ ≫ CommRingCat.ofHom g.toRingHom = c.φ := by
      ext b
      exact (IntermediateField.mem_fixingSubgroup_iff _ _ |>.mp hg) _ (hrange b)
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rw [left_smul_eq, ← c.fac, ← Category.assoc, ← Spec.map_comp, hfix]

theorem spec_fromSpec_cancel {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {L : CommRingCat.{u}}
    {a b : Γ(X, U) ⟶ L} (h : Spec.map a ≫ hU.fromSpec = Spec.map b ≫ hU.fromSpec) : a = b :=
  Spec.map_injective ((cancel_mono _).mp h)

/-- **(D4a)** `A(K) → A(Kb)` is injective, in terms of the underlying morphisms. -/
theorem left_eq_of_comp_eq (P₁ P₂ : ptsOver K K ⟶ A)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K Kb)) ≫ P₁.left =
      Spec.map (CommRingCat.ofHom (algebraMap K Kb)) ≫ P₂.left) : P₁.left = P₂.left := by
  have hpt : P₂.left (IsLocalRing.closedPoint K) = P₁.left (IsLocalRing.closedPoint K) := by
    have e : (Spec.map (CommRingCat.ofHom (algebraMap K Kb)) :
        Spec (.of Kb) ⟶ Spec (.of K)) (IsLocalRing.closedPoint Kb) =
        IsLocalRing.closedPoint K := Subsingleton.elim _ _
    have h1 : P₁.left ((Spec.map (CommRingCat.ofHom (algebraMap K Kb)) :
        Spec (.of Kb) ⟶ Spec (.of K)) (IsLocalRing.closedPoint Kb)) =
        P₂.left ((Spec.map (CommRingCat.ofHom (algebraMap K Kb)) :
        Spec (.of Kb) ⟶ Spec (.of K)) (IsLocalRing.closedPoint Kb)) :=
      congrArg (fun f : Spec (.of Kb) ⟶ A.left => f (IsLocalRing.closedPoint Kb)) h
    rw [e] at h1
    exact h1.symm
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
    (x := P₁.left (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  obtain ⟨φ₁, h₁⟩ := exists_chart_factor P₁.left hU hxU
  obtain ⟨φ₂, h₂⟩ := exists_chart_factor P₂.left hU (hpt ▸ hxU)
  have : φ₁ ≫ CommRingCat.ofHom (algebraMap K Kb) = φ₂ ≫ CommRingCat.ofHom (algebraMap K Kb) := by
    apply spec_fromSpec_cancel hU
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, h₁, h₂, h]
  have hφ : φ₁ = φ₂ := by
    ext b
    exact (algebraMap K Kb).injective (congrArg (fun h => h.hom b) this)
  rw [← h₁, ← h₂, hφ]

/-- **(D4b)** Galois descent for points. -/
theorem exists_pts_of_fixed_aux [CharZero K] [IsAlgClosure K Kb] [IsAbelianVariety K A]
    (x : Pts A Kb) (hx : ∀ g : Kb ≃ₐ[K] Kb, g • x = x) :
    ∃ P : Pts A K, Pts.map (Algebra.ofId K Kb) P = x := by
  haveI : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  obtain ⟨c⟩ := nonempty_pointChart A Kb x.toMul
  have hfix : ∀ g : Kb ≃ₐ[K] Kb, c.φ ≫ CommRingCat.ofHom g.toRingHom = c.φ := by
    intro g
    apply spec_fromSpec_cancel c.hU
    have h := congrArg (fun y : Pts A Kb => (Additive.toMul y).left) (hx g)
    simp only [left_smul_eq] at h
    rw [Spec.map_comp, Category.assoc, c.fac, ← c.fac]
    rw [← c.fac, ← Category.assoc] at h
    exact h
  have hmem : ∀ b, ∃ r : K, algebraMap K Kb r = c.φ b := by
    intro b
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (c.φ b)).mpr fun g =>
      congrArg (fun h => h.hom b) (hfix g)
  let e : K ≃+* (algebraMap K Kb).range := RingEquiv.ofBijective (algebraMap K Kb).rangeRestrict
    ⟨fun a b h => (algebraMap K Kb).injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  let ψ : Γ(A.left, c.U) →+* K :=
    e.symm.toRingHom.comp (c.φ.hom.codRestrict (algebraMap K Kb).range
      (fun b => by obtain ⟨r, hr⟩ := hmem b; exact ⟨r, hr⟩))
  have hψ : ∀ b, algebraMap K Kb (ψ b) = c.φ b := by
    intro b
    have h1 : e (ψ b) = (c.φ.hom.codRestrict (algebraMap K Kb).range
      (fun b => by obtain ⟨r, hr⟩ := hmem b; exact ⟨r, hr⟩)) b := by
      simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
    exact congrArg Subtype.val h1
  have hψφ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap K Kb) = c.φ := by
    ext b; exact hψ b
  have hcomp : chartMap A.hom c.U ≫ CommRingCat.ofHom ψ = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    ext r
    apply (algebraMap K Kb).injective
    have := congrArg (fun h => h.hom r) c.comp
    change algebraMap K Kb (ψ ((chartMap A.hom c.U).hom r)) = algebraMap K Kb r
    rw [hψ]
    exact this
  have hw : (Spec.map (CommRingCat.ofHom ψ) ≫ c.hU.fromSpec) ≫ A.hom = (ptsOver K K).hom := by
    rw [Category.assoc, fromSpec_comp A.hom c.U c.hU, ← Spec.map_comp, hcomp, Spec.map_id]
    show _ = Spec.map (CommRingCat.ofHom (algebraMap K K))
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨Additive.ofMul (Over.homMk (Spec.map (CommRingCat.ofHom ψ) ≫ c.hU.fromSpec) hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap K Kb)) ≫
    Spec.map (CommRingCat.ofHom ψ) ≫ c.hU.fromSpec = x.toMul.left
  rw [← c.fac, ← Category.assoc, ← Spec.map_comp, hψφ]

end KLOS.MordellWeil.Weak

end
