module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.GaloisDescent

set_option maxSynthPendingDepth 3

/-!
# D1: norm of a point of a group scheme (Brion 10.4.5, see `blueprint/B-descent.md` §2 Step 3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

/-- A scheme locally of finite type over `k` with a point has a point with values in a finite
extension of `k`. -/
theorem exists_finite_point {k : Type u} [Field k] {F : Scheme.{u}} (f : F ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (p : F) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k') (_ : Module.Finite k k')
      (z : Spec (CommRingCat.of k') ⟶ F), z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k')) := by
  let 𝒰 := F.affineCover
  let X := 𝒰.X (𝒰.idx p)
  obtain ⟨q, hq⟩ := 𝒰.covers p
  obtain ⟨A, ⟨e⟩⟩ : ∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A) := ⟨_, ⟨X.isoSpec⟩⟩
  let g' : Spec A ⟶ Spec (CommRingCat.of k) := e.inv ≫ 𝒰.f (𝒰.idx p) ≫ f
  let ψ : CommRingCat.of k ⟶ A := Spec.preimage g'
  have hψ : Spec.map ψ = g' := Spec.map_preimage g'
  have hft : ψ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map ψ) := by rw [hψ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  letI : Algebra k A := ψ.hom.toAlgebra
  haveI : Algebra.FiniteType k A := hft
  let P : PrimeSpectrum A := e.hom q
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  haveI := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (A ⧸ m) := inferInstance
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  refine ⟨A ⧸ m, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ e.inv ≫ 𝒰.f (𝒰.idx p), ?_⟩
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ g' = _
  rw [← hψ, ← Spec.map_comp]
  rfl

/-- Every finite extension of a field of characteristic `0` embeds in a finite Galois one. -/
theorem exists_galois_hom (k k' : Type u) [Field k] [CharZero k] [Field k'] [Algebra k k']
    [Module.Finite k k'] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L) (_ : IsGalois k L),
      Nonempty (k' →ₐ[k] L) := by
  let K := AlgebraicClosure k
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  let ι0 : k' →ₐ[k] K := IsAlgClosed.lift
  let L : IntermediateField k K := IntermediateField.normalClosure k k' K
  haveI : Normal k L := inferInstance
  haveI : FiniteDimensional k L := inferInstance
  haveI : Algebra.IsSeparable k L := inferInstance
  haveI : IsGalois k L := ⟨⟩
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨AlgHom.codRestrict ι0 L.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure ι0 ⟨a, rfl⟩)⟩⟩

section Galois

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L]
  [IsGalois k L]

/-- Norm of a point over a finite Galois extension. -/
theorem norm_point_galois (G H : Over (Spec (CommRingCat.of k))) [GrpObj G] [GrpObj H]
    [IsCommMonObj G] [IsCommMonObj H] (φ : G ⟶ H) [IsMonHom φ]
    (h : Sections H) (x : PtsAt G (algebraMap k L))
    (hx : x ≫ φ = PtsAt.ofSection H (algebraMap k L) h) :
    ∃ g : Sections G, g ≫ φ = h ^ Nat.card (L ≃ₐ[k] L) := by
  classical
  have hsm : ∀ (g : L ≃ₐ[k] L) (a : k), g • algebraMap k L a = algebraMap k L a := fun g a => by
    simp
  have hcomp : ∀ g : L ≃ₐ[k] L,
      (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L g).comp (algebraMap k L) = algebraMap k L :=
    fun g => RingHom.ext (hsm g)
  have hG : IsGaloisGroup (L ≃ₐ[k] L) k L := inferInstance
  haveI : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  haveI : Algebra.FinitePresentation k L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.Etale k L := Algebra.Etale.mk
  let w : PtsAt G (algebraMap k L) :=
    ∏ g : L ≃ₐ[k] L, PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L g) (hcomp g) x
  have key : ∀ (G' : Over (Spec (CommRingCat.of k))) [GrpObj G'] [IsCommMonObj G']
      (g τ : L ≃ₐ[k] L) (y : PtsAt G' (algebraMap k L)),
      PtsAt.map G' (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L g) (hcomp g)
        (PtsAt.map G' (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) y) =
      PtsAt.map G' (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L (g * τ)) (hcomp (g * τ)) y := by
    intro G' _ _ g τ y
    rw [PtsAt.map_map]
    exact PtsAt.map_congr G' (RingHom.ext fun a => rfl) _ _ y
  have hinv : ∀ g : L ≃ₐ[k] L,
      PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L g) (RingHom.ext (hsm g)) w = w := by
    intro g
    change PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L g) (hcomp g)
      (∏ τ : L ≃ₐ[k] L, PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x) = _
    rw [map_prod]
    simp only [key]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun τ => rfl)
  obtain ⟨s, hs⟩ := (Proofs.galois_descent_points G (B := L) (L ≃ₐ[k] L) hG hsm).2 w hinv
  refine ⟨s, ?_⟩
  refine (Proofs.galois_descent_points H (B := L) (L ≃ₐ[k] L) hG hsm).1 ?_
  have e1 : PtsAt.ofSection H (algebraMap k L) (s ≫ φ) = PtsAt.ofSection G (algebraMap k L) s ≫ φ := by
    simp [PtsAt.ofSection]
  have e2 : (∏ τ : L ≃ₐ[k] L, PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x) ≫ φ
      = ∏ τ : L ≃ₐ[k] L, (PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x ≫ φ) :=
    map_prod (IsMonHom.monoidHom φ _) _ _
  have e3 : ∀ τ : L ≃ₐ[k] L, PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x ≫ φ
      = PtsAt.ofSection H (algebraMap k L) h := by
    intro τ
    have : PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x ≫ φ =
        PtsAt.map H (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) (x ≫ φ) := by
      simp [PtsAt.map]
    rw [this, hx, PtsAt.map_ofSection]
  rw [e1, hs, map_pow]
  show w ≫ φ = _
  rw [show w = ∏ τ : L ≃ₐ[k] L, PtsAt.map G (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L τ) (hcomp τ) x
    from rfl, e2]
  simp only [e3, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

end Galois

/-- **D1.** `φ : G ⟶ H` a homomorphism of commutative group schemes locally of finite type over a
field `k` of characteristic `0`, `h ∈ H(k)` which is the image of an `Ω`-point of `G` for some
extension field `Ω`.  Then some positive multiple of `h` is the image of a `k`-point of `G`
(group law written multiplicatively). -/
theorem norm_point_of_dominant {k : Type u} [Field k] [CharZero k]
    (G H : Over (Spec (CommRingCat.of k))) [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (φ : G ⟶ H) [IsMonHom φ]
    (Ω : Type u) [Field Ω] [Algebra k Ω] (h : Sections H) (g' : PtsAt G (algebraMap k Ω))
    (hg' : g' ≫ φ = PtsAt.ofSection H (algebraMap k Ω) h) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : Sections G, g ≫ φ = h ^ n := by
  classical
  -- the fibre `F = φ⁻¹(h)`
  let hL : Spec (CommRingCat.of k) ⟶ H.left := h.left
  have hLw : hL ≫ H.hom = 𝟙 _ := Over.w h
  have hLft : LocallyOfFiniteType hL :=
    @locallyOfFiniteType_of_comp _ _ _ hL H.hom (by rw [hLw]; infer_instance)
  let F : Scheme.{u} := pullback φ.left hL
  have hfst : LocallyOfFiniteType (pullback.fst φ.left hL) := inferInstance
  have hcond : pullback.fst φ.left hL ≫ G.hom = pullback.snd φ.left hL := by
    have := pullback.condition (f := φ.left) (g := hL)
    have h2 := congrArg (· ≫ H.hom) this
    simp only [Category.assoc, Over.w, hLw, Category.comp_id] at h2
    exact h2
  haveI : LocallyOfFiniteType (pullback.snd φ.left hL) := by
    rw [← hcond]; infer_instance
  let y : Spec (CommRingCat.of Ω) ⟶ F := pullback.lift g'.left
    (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (by
      have := congrArg Over.Hom.left hg'
      simpa [PtsAt.ofSection] using this)
  obtain ⟨k', _, _, _, z, hz⟩ := exists_finite_point (pullback.snd φ.left hL)
    (y.base ⟨(⊥ : Ideal Ω), inferInstance⟩)
  let x : PtsAt G (algebraMap k k') := Over.homMk (z ≫ pullback.fst φ.left hL) (by
    simp only [Over.mk_hom, Category.assoc, hcond]
    exact hz)
  have hx : x ≫ φ = PtsAt.ofSection H (algebraMap k k') h := by
    apply Over.OverMorphism.ext
    have e : (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          Over (Spec (CommRingCat.of k)))).left =
        Spec.map (CommRingCat.ofHom (algebraMap k k')) := by
      simpa using Over.w (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          Over (Spec (CommRingCat.of k))))
    change (z ≫ pullback.fst φ.left hL) ≫ φ.left = (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :
          Over (Spec (CommRingCat.of k)))).left ≫ hL
    rw [e, Category.assoc, pullback.condition, ← Category.assoc, hz]
  obtain ⟨L, _, _, _, _, ⟨ι⟩⟩ := exists_galois_hom k k'
  let xL : PtsAt G (algebraMap k L) :=
    PtsAt.map G ι.toRingHom (by ext; simp) x
  have hxL : xL ≫ φ = PtsAt.ofSection H (algebraMap k L) h := by
    have : xL ≫ φ = PtsAt.map H ι.toRingHom (by ext; simp) (x ≫ φ) := by
      simp [xL, PtsAt.map]
    rw [this, hx, PtsAt.map_ofSection]
  obtain ⟨g, hg⟩ := norm_point_galois L G H φ h xL hxL
  exact ⟨_, Nat.card_pos, g, hg⟩

end KLOS.Descent

end
