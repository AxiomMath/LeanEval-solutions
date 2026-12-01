module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.PointsAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree

set_option maxSynthPendingDepth 3

/-!
# Points of a group scheme over a field in finite extensions (helpers for `generic_dim_eq_genus`)

* `ptsAt_map_injective`: `X(E) → X(F)` is injective for an injective map of fields `E → F`
  (`Spec F → Spec E` is a flat surjection, hence an epimorphism of schemes).
* `exists_intermediate_pts`: for `M/L` algebraic, every `M`-point of a scheme locally of finite
  type over `L` is defined over a finite subextension.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2

theorem epi_specMap_field {E F : Type u} [Field E] [Field F] (ρ : E →+* F) :
    Epi (Spec.map (CommRingCat.ofHom ρ)) := by
  haveI : Flat (Spec.map (CommRingCat.ofHom ρ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    algebraize [ρ]
    exact (inferInstance : Module.Flat E F)
  haveI : Surjective (Spec.map (CommRingCat.ofHom ρ)) := by
    rw [surjective_iff]
    algebraize [ρ]
    haveI : Module.FaithfullyFlat E F := inferInstance
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := E) (B := F)
  exact Flat.epi_of_flat_of_surjective _

variable {L : Type u} [Field L] (X : Over (Spec (CommRingCat.of L))) [GrpObj X]

theorem ptsAt_map_injective {E F : Type u} [Field E] [Field F] (ψ : L →+* E) (ρ : E →+* F)
    (ψ' : L →+* F) (h : ρ.comp ψ = ψ') : Function.Injective (PtsAt.map X ρ h) := by
  haveI := epi_specMap_field ρ
  intro x y hxy
  have h1 := congrArg (fun z => z.left) hxy
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left] at h1
  exact Over.OverMorphism.ext ((cancel_epi _).1 h1)

section Descent

open KLOS.MordellWeil.Weak

variable {M : Type u} [Field M] [Algebra L M]

/-- The points of `X` over the subextension `E` as points over `M`. -/
def ptsIn (E : IntermediateField L M) : PtsAt X (algebraMap L E) →* PtsAt X (algebraMap L M) :=
  PtsAt.map X E.val.toRingHom E.val.comp_algebraMap

theorem ptsIn_injective (E : IntermediateField L M) : Function.Injective (ptsIn X E) :=
  ptsAt_map_injective X _ _ _ _

theorem ptsIn_mono {E E' : IntermediateField L M} (h : E ≤ E') :
    (ptsIn X E).range ≤ (ptsIn X E').range := by
  rintro _ ⟨y, rfl⟩
  refine ⟨PtsAt.map X (IntermediateField.inclusion h).toRingHom
    (by ext; rfl) y, ?_⟩
  exact (PtsAt.map_map X _ _ _ _ y).trans (PtsAt.map_congr X (by ext; rfl) _ _ y)

/-- Every `M`-point of a scheme locally of finite type over `L`, for `M/L` algebraic, is defined
over a finite subextension. -/
theorem exists_intermediate_pts [Algebra.IsAlgebraic L M] [LocallyOfFiniteType X.hom]
    (x : PtsAt X (algebraMap L M)) :
    ∃ E : IntermediateField L M, FiniteDimensional L E ∧ x ∈ (ptsIn X E).range := by
  obtain ⟨c⟩ := nonempty_pointChart X M x
  letI : Algebra L Γ(X.left, c.U) := (chartMap X.hom c.U).hom.toAlgebra
  haveI : Algebra.FiniteType L Γ(X.left, c.U) := finiteType_chartMap X.hom c.hU
  let φa : Γ(X.left, c.U) →ₐ[L] M :=
    { c.φ.hom with
      commutes' := fun r => by
        have := congrArg (fun h => h.hom r) c.comp
        exact this }
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra L Γ(X.left, c.U)).FG)
  let S : Set M := φa '' (s : Set Γ(X.left, c.U))
  haveI : Finite S := (s.finite_toSet.image φa).to_subtype
  let E : IntermediateField L M := IntermediateField.adjoin L S
  have hrange : ∀ b : Γ(X.left, c.U), φa b ∈ E := by
    intro b
    have hb : b ∈ Algebra.adjoin L (s : Set Γ(X.left, c.U)) := by rw [hs]; trivial
    have : φa b ∈ (Algebra.adjoin L (s : Set Γ(X.left, c.U))).map φa := ⟨b, hb, rfl⟩
    rw [← Algebra.adjoin_image] at this
    exact Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin L S hy) this
  refine ⟨E, IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  let φE : Γ(X.left, c.U) ⟶ CommRingCat.of E :=
    CommRingCat.ofHom (c.φ.hom.codRestrict E.toSubfield (fun b => hrange b))
  have hφE : φE ≫ CommRingCat.ofHom E.val.toRingHom = c.φ := by
    ext b; rfl
  have hcomp : chartMap X.hom c.U ≫ φE = CommRingCat.ofHom (algebraMap L E) := by
    ext r
    exact congrArg (fun h => h.hom r) c.comp
  refine ⟨Over.homMk (Spec.map φE ≫ c.hU.fromSpec) ?_, ?_⟩
  · simp only [Over.mk_hom]
    rw [Category.assoc, fromSpec_comp X.hom c.U c.hU, ← Spec.map_comp, hcomp]
  · apply Over.OverMorphism.ext
    simp only [ptsIn, PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp, hφE, c.fac]

end Descent

section Count

open scoped CategoryTheory.MonObj

theorem ofSection_id_bijective' {M : Type u} [Field M] (A : Over (Spec (CommRingCat.of M)))
    [GrpObj A] : Function.Bijective (PtsAt.ofSection A (RingHom.id M)) := by
  have : IsIso (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) : Over (Spec (CommRingCat.of M)))) := by
    have : IsIso (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
          Over (Spec (CommRingCat.of M)))).left := by
      show IsIso (Spec.map (CommRingCat.ofHom (RingHom.id M)))
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    haveI : IsIso ((Over.forget _).map (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
          Over (Spec (CommRingCat.of M))))) := this
    exact isIso_of_reflects_iso _ (Over.forget _)
  constructor
  · intro a b h
    exact (cancel_epi _).1 h
  · intro b
    exact ⟨inv (CartesianMonoidalCategory.toUnit _) ≫ b, by simp [PtsAt.ofSection]⟩

/-- `A(M)[ℓ]` has `ℓ ^ (2 dim A)` elements for an abelian variety over an algebraically closed
field `M` in which `ℓ` is invertible. -/
theorem card_torsion_ptsAt {M : Type u} [Field M] [IsAlgClosed M]
    (A : Over (Spec (CommRingCat.of M))) [GrpObj A] [IsAbelianVariety M A] (ℓ : ℕ)
    (hu : IsUnit (ℓ : M)) :
    Nat.card {x : PtsAt A (RingHom.id M) // x ^ ℓ = 1} =
      ℓ ^ (2 * Stacks.Groupoids.abelianVarietyDimension A) := by
  obtain ⟨e1⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit M A ℓ hu
  let eA : Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ A) ≃+ Additive (PtsAt A (RingHom.id M)) :=
    (MulEquiv.ofBijective (PtsAt.ofSection A (RingHom.id M)) (ofSection_id_bijective' A)).toAdditive
  have hT : {x : PtsAt A (RingHom.id M) // x ^ ℓ = 1} ≃
      AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ A)) ℓ :=
    Equiv.subtypeEquiv (Additive.ofMul.trans eA.symm.toEquiv) (fun x => by
      change x ^ ℓ = 1 ↔ (ℓ : ℤ) • eA.symm (Additive.ofMul x) = 0
      have key : (ℓ : ℤ) • Additive.ofMul x = Additive.ofMul (x ^ ℓ) := by
        rw [← zpow_natCast, ofMul_zpow]
      rw [← map_zsmul, map_eq_zero_iff _ eA.symm.injective, key]
      exact ofMul_eq_zero.symm)
  have hc := Nat.card_congr (hT.trans e1.toEquiv)
  haveI : NeZero ℓ := ⟨by rintro rfl; simp at hu⟩
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hc

end Count

section Main

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts')

variable {L : Type u} [Field L]

theorem exists_prime_isUnit (M : Type u) [Field M] : ∃ ℓ : ℕ, ℓ.Prime ∧ IsUnit (ℓ : M) := by
  obtain ⟨p, hp⟩ := CharP.exists M
  by_cases h0 : p = 0
  · subst h0
    refine ⟨2, Nat.prime_two, ?_⟩
    haveI := hp
    have : CharZero M := CharP.charP_to_charZero M
    exact (Nat.cast_ne_zero.2 two_ne_zero : ((2 : ℕ) : M) ≠ 0).isUnit
  · obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
    refine ⟨ℓ, hℓ, ?_⟩
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff M p]
    intro hd
    have hpp := (CharP.char_is_prime_or_zero M p).resolve_right h0
    rcases hℓ.eq_one_or_self_of_dvd p hd with h1 | h1
    · exact hpp.one_lt.ne' h1
    · omega

/-- `X(L̄)[ℓ]` has `ℓ ^ (2 dim X)` elements. -/
theorem card_torsion_pts_algClosure (X : Over (Spec (CommRingCat.of L))) [GrpObj X]
    [IsAbelianVariety L X] (ℓ : ℕ) (hu : IsUnit (ℓ : AlgebraicClosure L)) :
    Nat.card {x : PtsAt X (algebraMap L (AlgebraicClosure L)) // x ^ ℓ = 1} =
      ℓ ^ (2 * Stacks.Groupoids.abelianVarietyDimension X) := by
  set M := AlgebraicClosure L with hM
  haveI : IsAbelianVariety M (restrictGrpObj M X) :=
    inferInstanceAs (IsAbelianVariety M
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L M)))).obj X))
  have hdim : Stacks.Groupoids.abelianVarietyDimension (restrictGrpObj M X) =
      Stacks.Groupoids.abelianVarietyDimension X :=
    KLOS.AV.abelianVarietyDimension_pullback X
  let eM : PtsAt (restrictGrpObj M X) (RingHom.id M) ≃* PtsAt X (algebraMap L M) :=
    restrictPts' X (RingHom.id M) (algebraMap L M) (RingHom.id_comp _)
  rw [← hdim, ← card_torsion_ptsAt (restrictGrpObj M X) ℓ hu]
  exact Nat.card_congr (Equiv.subtypeEquiv eM.symm.toEquiv (fun x => by
    change x ^ ℓ = 1 ↔ (eM.symm x) ^ ℓ = 1
    rw [← map_pow, map_eq_one_iff _ eM.symm.injective]))

/-- Over a large enough finite subextension `E` of an algebraic closure, `X(E)[ℓ]` is as big as
possible: it has `ℓ ^ (2 dim X)` elements. -/
theorem exists_card_torsion (X : Over (Spec (CommRingCat.of L))) [GrpObj X] [IsAbelianVariety L X]
    (ℓ : ℕ) (hu : IsUnit (ℓ : AlgebraicClosure L)) :
    ∃ E₀ : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E₀ ∧
      ∀ E : IntermediateField L (AlgebraicClosure L), E₀ ≤ E →
        Nat.card {x : PtsAt X (algebraMap L E) // x ^ ℓ = 1} =
          ℓ ^ (2 * Stacks.Groupoids.abelianVarietyDimension X) := by
  set M := AlgebraicClosure L with hM
  have hcard := card_torsion_pts_algClosure X ℓ hu
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hu
  haveI : Finite {x : PtsAt X (algebraMap L M) // x ^ ℓ = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI : LocallyOfFiniteType X.hom := inferInstance
  choose E hE hmem using fun t : {x : PtsAt X (algebraMap L M) // x ^ ℓ = 1} =>
    exists_intermediate_pts X t.1
  haveI : ∀ t, FiniteDimensional L (E t) := hE
  refine ⟨⨆ t, E t, inferInstance, fun E' hE' => ?_⟩
  rw [← hcard]
  refine Nat.card_eq_of_bijective
    (fun x => ⟨ptsIn X E' x.1, by rw [← map_pow, x.2, map_one]⟩) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (ptsIn_injective X E' (congrArg Subtype.val hxy))
  · intro t
    obtain ⟨y, hy⟩ := ptsIn_mono X (le_trans (le_iSup E t) hE') (hmem t)
    refine ⟨⟨y, ptsIn_injective X E' ?_⟩, Subtype.ext hy⟩
    rw [map_pow, hy, map_one]
    exact t.2

theorem essFT_algebraMap_intermediate {E : IntermediateField L (AlgebraicClosure L)}
    [FiniteDimensional L E] : EssFT (algebraMap L E) := by
  unfold EssFT
  have h : (algebraMap L E).toAlgebra = (inferInstance : Algebra L E) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]
  haveI : Algebra.FiniteType L E := Module.Finite.finiteType (R := L) (A := E)
  exact Algebra.EssFiniteType.of_finiteType L E

/-- **Dimension from finite-level points.**  Two abelian varieties over a field `L` whose groups of
points over every finite extension (`EssFT` fields) are isomorphic have the same dimension (count
`ℓ`-torsion over a finite extension containing all the `ℓ`-torsion). -/
theorem abelianVarietyDimension_eq_of_finite_ptsEquiv {X Y : Over (Spec (CommRingCat.of L))}
    [GrpObj X] [GrpObj Y] [IsAbelianVariety L X] [IsAbelianVariety L Y]
    (e : ∀ (F : Type u) [Field F] (φ : L →+* F), EssFT φ → (PtsAt X φ ≃* PtsAt Y φ)) :
    Stacks.Groupoids.abelianVarietyDimension X = Stacks.Groupoids.abelianVarietyDimension Y := by
  obtain ⟨ℓ, hℓ, hu⟩ := exists_prime_isUnit (AlgebraicClosure L)
  obtain ⟨EX, hEX, hX⟩ := exists_card_torsion X ℓ hu
  obtain ⟨EY, hEY, hY⟩ := exists_card_torsion Y ℓ hu
  haveI := hEX
  haveI := hEY
  haveI : FiniteDimensional L (EX ⊔ EY : IntermediateField L (AlgebraicClosure L)) :=
    IntermediateField.finiteDimensional_sup EX EY
  have h1 := hX (EX ⊔ EY) le_sup_left
  have h2 := hY (EX ⊔ EY) le_sup_right
  let eE := e (EX ⊔ EY : IntermediateField L (AlgebraicClosure L)) (algebraMap L _)
    essFT_algebraMap_intermediate
  have h3 : Nat.card {x : PtsAt X (algebraMap L (EX ⊔ EY : IntermediateField L (AlgebraicClosure L))) //
      x ^ ℓ = 1} = Nat.card {x : PtsAt Y (algebraMap L (EX ⊔ EY :
        IntermediateField L (AlgebraicClosure L))) // x ^ ℓ = 1} :=
    Nat.card_congr (Equiv.subtypeEquiv eE.toEquiv (fun x => by
      change x ^ ℓ = 1 ↔ (eE x) ^ ℓ = 1
      rw [← map_pow, map_eq_one_iff _ eE.injective]))
  rw [h1, h2] at h3
  have := Nat.pow_right_injective hℓ.two_le h3
  omega

end Main

end KLOS.Neron.Spec.R2

end
