module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion

set_option maxSynthPendingDepth 3

/-!
# Transfer of the valuative criterion along a natural bijection of `K'`-points

If two `K'`-schemes `G, H` have naturally bijective sets of `T`-points over `K'` for all rings `T`
(natural in `T`), then `H` satisfies the valuative criterion over `K'` iff `G` does.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {K' : Type u} [Field K'] {G H : Scheme.{u}}
  (g : G ⟶ Spec (.of K')) (h : H ⟶ Spec (.of K'))

/-- `T`-points of `G` over `K'` (for the structure map `ψ : K' → T`). -/
abbrev OverPts {X : Scheme.{u}} (x : X ⟶ Spec (.of K')) (T : Type u) [CommRing T]
    (ψ : K' →+* T) : Type u :=
  {u : Spec (.of T) ⟶ X // u ≫ x = Spec.map (CommRingCat.ofHom ψ)}

/-- A natural bijection of `K'`-points. -/
structure PtsIso where
  e : ∀ (T : Type u) [CommRing T] (ψ : K' →+* T), OverPts g T ψ ≃ OverPts h T ψ
  natural : ∀ (T T' : Type u) [CommRing T] [CommRing T'] (ψ : K' →+* T) (ρ : T →+* T')
    (u : OverPts g T ψ),
    (e T' (ρ.comp ψ) ⟨Spec.map (CommRingCat.ofHom ρ) ≫ u.1, by
      rw [Category.assoc, u.2, ← Spec.map_comp]; rfl⟩).1 =
      Spec.map (CommRingCat.ofHom ρ) ≫ (e T ψ u).1

variable {g h}

theorem PtsIso.valuativeCriterion (E : PtsIso g h) (hV : ValuativeCriterion h) :
    ValuativeCriterion g := by
  intro S
  letI := S.commRing
  letI := S.field
  letI := S.algebra
  let ψ : K' →+* S.R := (Spec.preimage S.i₂).hom
  have hψ : S.i₂ = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage S.i₂).symm
  let ι : S.R →+* S.K := algebraMap S.R S.K
  have hcomp : ∀ {X : Scheme.{u}} (x : X ⟶ Spec (.of K')) (u : Spec (.of S.R) ⟶ X)
      (v : Spec (.of S.K) ⟶ X), True := fun _ _ _ => trivial
  have hmap : Spec.map (CommRingCat.ofHom ι) ≫ S.i₂ =
      Spec.map (CommRingCat.ofHom (ι.comp ψ)) := by
    rw [hψ, ← Spec.map_comp]; rfl
  let pt1 : OverPts g S.K (ι.comp ψ) := ⟨S.i₁, by rw [← hmap]; exact S.commSq.w⟩
  let S' : ValuativeCommSq h :=
    { R := S.R, commRing := S.commRing, domain := S.domain, valuationRing := S.valuationRing,
      K := S.K, field := S.field, algebra := S.algebra, isFractionRing := S.isFractionRing,
      i₁ := (E.e S.K (ι.comp ψ) pt1).1, i₂ := S.i₂,
      commSq := ⟨by rw [(E.e S.K (ι.comp ψ) pt1).2, hmap]⟩ }
  have hnat : ∀ l : Spec (.of S.R) ⟶ G, (hl : l ≫ g = S.i₂) →
      (E.e S.K (ι.comp ψ) ⟨Spec.map (CommRingCat.ofHom ι) ≫ l, by
        rw [Category.assoc, hl, hmap]⟩).1 =
      Spec.map (CommRingCat.ofHom ι) ≫ (E.e S.R ψ ⟨l, by rw [hl, hψ]⟩).1 :=
    fun l hl => E.natural S.R S.K ψ ι ⟨l, by rw [hl, hψ]⟩
  let toLift : S.commSq.LiftStruct → S'.commSq.LiftStruct := fun l =>
    { l := (E.e S.R ψ ⟨l.l, by rw [l.fac_right, hψ]⟩).1
      fac_left := by
        have h1 := hnat l.l l.fac_right
        have h2 : (⟨Spec.map (CommRingCat.ofHom ι) ≫ l.l, by
            rw [Category.assoc, l.fac_right, hmap]⟩ : OverPts g S.K (ι.comp ψ)) = pt1 :=
          Subtype.ext l.fac_left
        rw [h2] at h1
        exact h1.symm
      fac_right := by
        rw [(E.e S.R ψ _).2, hψ] }
  let ofLift : S'.commSq.LiftStruct → S.commSq.LiftStruct := fun l' =>
    { l := ((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).1
      fac_left := by
        have h3 := hnat ((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).1
          (by rw [((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).2, hψ])
        have h4 : (E.e S.R ψ ((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩)).1 = l'.l := by
          rw [Equiv.apply_symm_apply]
        let a : OverPts g S.K (ι.comp ψ) :=
          ⟨Spec.map (CommRingCat.ofHom ι) ≫
            ((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).1, by
            rw [Category.assoc, ((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).2,
              ← Spec.map_comp]; rfl⟩
        have h5 : E.e S.K (ι.comp ψ) a = E.e S.K (ι.comp ψ) pt1 :=
          Subtype.ext (h3.trans ((congrArg _ h4).trans l'.fac_left))
        exact congrArg Subtype.val ((E.e S.K (ι.comp ψ)).injective h5)
      fac_right := by
        rw [((E.e S.R ψ).symm ⟨l'.l, by rw [l'.fac_right, hψ]⟩).2, hψ] }
  have hext : ∀ a b : S.commSq.LiftStruct, a.l = b.l → a = b := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ rfl
    rfl
  have hofto : ∀ a : S.commSq.LiftStruct, ofLift (toLift a) = a := by
    intro a
    apply hext
    show ((E.e S.R ψ).symm (E.e S.R ψ ⟨a.l, _⟩)).1 = a.l
    rw [Equiv.symm_apply_apply]
  haveI : Unique S'.commSq.LiftStruct := (hV S').some
  exact ⟨{ default := ofLift default
           uniq := fun a => by
             rw [← hofto a]
             congr 1
             exact Subsingleton.elim _ _ }⟩

/-- If `h` is proper and `g` is of finite type and quasi-separated (hence quasi-compact too), and
`g, h` have naturally bijective `K'`-points, then `g` is proper. -/
theorem PtsIso.isProper (E : PtsIso g h) [IsProper h] [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFiniteType g] : IsProper g := by
  have h1 : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) h := by
    rw [← IsProper.eq_valuativeCriterion]
    infer_instance
  have h2 : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) g :=
    ⟨⟨⟨E.valuativeCriterion h1.1.1.1, ‹_›⟩, ‹_›⟩, ‹_›⟩
  rw [← IsProper.eq_valuativeCriterion] at h2
  exact h2

end KLOS.MordellWeil.Weak.Spreading.E2c

end
