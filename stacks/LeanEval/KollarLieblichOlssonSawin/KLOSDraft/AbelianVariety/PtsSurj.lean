module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Lagrange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FiniteHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel

set_option maxSynthPendingDepth 3

/-!
# Injective homomorphisms of abelian varieties of the same dimension are surjective on points

Over an algebraically closed field `M`, an abelian variety hom `φ : A ⟶ B` which is injective on
`M`-points has a kernel `K` with a single point (closed points of the Jacobson scheme `K` are
`M`-points, and `K(M) = {0}`), hence `K ⟶ Spec M` is finite, `φ` is finite
(`isFinite_left_of_finite_ker`), hence surjective by `surjective_of_finite_of_dim_le` when
`dim A = dim B`; surjectivity on `M`-points is `exists_point_lift`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

namespace KLOS.AV

variable {M : Type u} [Field M] [IsAlgClosed M] {A B : Over (Spec (.of M))} [GrpObj A] [GrpObj B]
  (φ : A ⟶ B)

theorem subsingleton_ker_of_inj [IsMonHom φ] [IsProper A.hom] [IsSeparated B.hom]
    (hpts : ∀ a a' : Spec (.of M) ⟶ A.left, a ≫ A.hom = 𝟙 _ → a' ≫ A.hom = 𝟙 _ →
      a ≫ φ.left = a' ≫ φ.left → a = a') :
    Subsingleton (pullback φ.left (unitSec B) : Scheme) := by
  have hφ : φ.left ≫ B.hom = A.hom := Over.w φ
  have hη : unitSec B ≫ B.hom = 𝟙 _ := by simpa [unitSec] using Over.w η[B]
  haveI : IsProper (φ.left ≫ B.hom) := by rw [hφ]; infer_instance
  haveI : IsProper φ.left := IsProper.of_comp φ.left B.hom
  set g := pullback.snd φ.left (unitSec B) with hg
  haveI : LocallyOfFiniteType g := inferInstance
  haveI : JacobsonSpace (pullback φ.left (unitSec B) : Scheme) :=
    LocallyOfFiniteType.jacobsonSpace g
  have hsec : ∀ s s' : Spec (.of M) ⟶ (pullback φ.left (unitSec B) : Scheme),
      s ≫ g = 𝟙 _ → s' ≫ g = 𝟙 _ → s = s' := by
    intro s s' hs hs'
    have key : ∀ t : Spec (.of M) ⟶ (pullback φ.left (unitSec B) : Scheme), t ≫ g = 𝟙 _ →
        (t ≫ pullback.fst φ.left (unitSec B)) ≫ A.hom = 𝟙 _ ∧
        (t ≫ pullback.fst φ.left (unitSec B)) ≫ φ.left = unitSec B := by
      intro t ht
      have hc : pullback.fst φ.left (unitSec B) ≫ φ.left = g ≫ unitSec B := pullback.condition
      refine ⟨?_, ?_⟩
      · have h1 : pullback.fst φ.left (unitSec B) ≫ A.hom = g ≫ 𝟙 _ := by
          rw [← hφ, ← Category.assoc, hc, Category.assoc, hη]
        rw [Category.assoc, h1, ← Category.assoc t, ht, Category.id_comp]
      · rw [Category.assoc, hc, ← Category.assoc t, ht, Category.id_comp]
    obtain ⟨k1, k2⟩ := key s hs
    obtain ⟨k1', k2'⟩ := key s' hs'
    have := hpts _ _ k1 k1' (k2.trans k2'.symm)
    apply pullback.hom_ext this
    rw [hs, hs']
  have h0 : unitSec A ≫ φ.left = unitSec B := by
    have h := congrArg (fun m => m.left) (IsMonHom.one_hom (f := φ))
    rw [unitSec, unitSec, ← Over.comp_left]; exact h
  have hηA : unitSec A ≫ A.hom = 𝟙 _ := by simpa [unitSec] using Over.w η[A]
  let s0 : Spec (.of M) ⟶ (pullback φ.left (unitSec B) : Scheme) :=
    pullback.lift (unitSec A) (𝟙 _) (by rw [h0, Category.id_comp])
  haveI : Nonempty (pullback φ.left (unitSec B) : Scheme) := ⟨s0 (IsLocalRing.closedPoint M)⟩
  have hne : ∃ x : (pullback φ.left (unitSec B) : Scheme), IsClosed {x} := by
    by_contra h
    push Not at h
    have h2 : closedPoints (pullback φ.left (unitSec B) : Scheme) = ∅ := by
      ext z; simpa [mem_closedPoints_iff] using h z
    have := closure_closedPoints (X := (pullback φ.left (unitSec B) : Scheme))
    rw [h2, closure_empty] at this
    obtain ⟨z⟩ := ‹Nonempty (pullback φ.left (unitSec B) : Scheme)›
    exact absurd (this ▸ Set.mem_univ z) (Set.notMem_empty z)
  obtain ⟨e, he⟩ := hne
  have hall : ∀ x, IsClosed {x} → x = e := by
    intro x hx
    have := hsec (pointOfClosedPoint g x hx) (pointOfClosedPoint g e he)
      (pointOfClosedPoint_comp _ _ _) (pointOfClosedPoint_comp _ _ _)
    have h1 : x = (pointOfClosedPoint g x hx) (IsLocalRing.closedPoint M) :=
      (pointOfClosedPoint_apply _ _ _ _).symm
    have h2 : e = (pointOfClosedPoint g e he) (IsLocalRing.closedPoint M) :=
      (pointOfClosedPoint_apply _ _ _ _).symm
    rw [h1, h2]
    exact congrArg (fun m => m (IsLocalRing.closedPoint M)) this
  have hcl : closure (closedPoints (pullback φ.left (unitSec B) : Scheme)) ⊆ {e} :=
    closure_minimal (fun x hx => hall x (by simpa [closedPoints] using hx)) he
  refine ⟨fun a b => ?_⟩
  have ha := hcl (by rw [closure_closedPoints]; exact Set.mem_univ a)
  have hb := hcl (by rw [closure_closedPoints]; exact Set.mem_univ b)
  rw [ha, hb]

theorem isFinite_left_of_inj [IsMonHom φ] [IsProper A.hom] [IsSeparated B.hom]
    (hpts : ∀ a a' : Spec (.of M) ⟶ A.left, a ≫ A.hom = 𝟙 _ → a' ≫ A.hom = 𝟙 _ →
      a ≫ φ.left = a' ≫ φ.left → a = a') : IsFinite φ.left := by
  haveI hs : Subsingleton (pullback φ.left η[B].left : Scheme) := subsingleton_ker_of_inj φ hpts
  refine isFinite_left_of_finite_ker φ ?_
  rw [kerHom_eq_snd]
  have hφ : φ.left ≫ B.hom = A.hom := Over.w φ
  haveI : IsProper (φ.left ≫ B.hom) := by rw [hφ]; infer_instance
  haveI : IsProper φ.left := IsProper.of_comp φ.left B.hom
  haveI : IsProper (pullback.snd φ.left η[B].left) := inferInstance
  haveI : LocallyQuasiFinite (pullback.snd φ.left η[B].left) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun b => Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- **Injective on `M`-points + equal dimension ⇒ surjective on `M`-points** (`M = M̄`). -/
theorem exists_point_of_inj_of_dim_eq [IsCommMonObj A] [IsCommMonObj B] [IsAbelianVariety M A]
    [IsAbelianVariety M B] [IsMonHom φ]
    (hpts : ∀ a a' : Spec (.of M) ⟶ A.left, a ≫ A.hom = 𝟙 _ → a' ≫ A.hom = 𝟙 _ →
      a ≫ φ.left = a' ≫ φ.left → a = a')
    (hd : Stacks.Groupoids.abelianVarietyDimension A =
      Stacks.Groupoids.abelianVarietyDimension B)
    (b : Spec (.of M) ⟶ B.left) (hb : b ≫ B.hom = 𝟙 _) :
    ∃ a : Spec (.of M) ⟶ A.left, a ≫ A.hom = 𝟙 _ ∧ a ≫ φ.left = b := by
  haveI := isFinite_left_of_inj φ hpts
  haveI : Surjective φ.left := surjective_of_finite_of_dim_le φ hd.ge
  haveI : LocallyOfFiniteType A.hom := inferInstance
  have hsp : specΩ (L := M) M = 𝟙 _ := by
    simp [specΩ, Algebra.algebraMap_self]
  obtain ⟨a, ha, hab⟩ := exists_point_lift (L := M) M φ b (by rw [hsp, hb])
  exact ⟨a, by rw [ha, hsp], hab⟩

end KLOS.AV

end
