module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel

set_option maxSynthPendingDepth 3

/-!
# Divisibility of points of abelian varieties

Two facts used in the trace argument: a nonempty finite scheme over an algebraically closed field
has a rational point, and the group of points of an abelian variety over an algebraically closed
field is divisible.

## Main results
* `KLOS.Descent.exists_section_of_finite` : a nonempty finite scheme over `Spec Ω`, with `Ω`
  algebraically closed, has an `Ω`-point.
* `KLOS.Descent.constPts_divisible_proof` : the points of an abelian variety over an algebraically
  closed field are divisible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

/-- A finite scheme over `Spec Ω` (`Ω` algebraically closed) that is nonempty has an `Ω`-point. -/
theorem exists_section_of_finite {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {P : Scheme.{u}}
    (g : P ⟶ Spec (CommRingCat.of Ω)) [IsFinite g] [Nonempty P] :
    ∃ s : Spec (CommRingCat.of Ω) ⟶ P, s ≫ g = 𝟙 _ := by
  haveI : IsAffineHom g := inferInstance
  haveI : IsAffine P := isAffine_of_isAffineHom g
  let e : P ≅ Spec Γ(P, ⊤) := P.isoSpec
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of Ω ⟶ Γ(P, ⊤), Spec.map φ = e.inv ≫ g := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ g)
    exact ⟨φ, hφ⟩
  haveI : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  haveI : LocallyOfFiniteType (Spec.map φ) := inferInstance
  have hfin : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  letI : Algebra Ω Γ(P, ⊤) := φ.hom.toAlgebra
  haveI : Nontrivial Γ(P, ⊤) := by
    have : Nonempty (PrimeSpectrum Γ(P, ⊤)) := ⟨e.hom (Classical.arbitrary P)⟩
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp this
  haveI : Algebra.FiniteType Ω Γ(P, ⊤) := hfin
  obtain ⟨ρ⟩ := exists_algHom_of_finiteType Ω Γ(P, ⊤)
  refine ⟨Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ e.inv, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of Ω)
  ext x
  simp [Algebra.algebraMap_eq_smul_one]
  exact ρ.commutes x

variable {k : Type u} [Field k]

/-- **N5.** The points of an abelian variety over an algebraically closed field are divisible. -/
theorem constPts_divisible_proof (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (a : constPts B Ω) (n : ℕ) (hn : 0 < n) : ∃ a' : constPts B Ω, a' ^ n = a := by
  haveI : NeZero (n : ℤ) := ⟨by exact_mod_cast hn.ne'⟩
  let m : B ⟶ B := KLOS.AV.mulN B n
  haveI : KLOS.AV.IsIsogeny m := inferInstance
  haveI : IsProper B.hom := inferInstance
  haveI : IsSeparated B.hom := inferInstance
  haveI : IsFinite m.left := KLOS.AV.IsIsogeny.isFinite_left m
  haveI : Surjective m.left := ⟨(inferInstance : KLOS.AV.IsIsogeny m).surjective⟩
  haveI : Nonempty ↑(pullback a.left m.left).toPresheafedSpace := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
    obtain ⟨y, _⟩ := (Surjective.surj (f := pullback.fst a.left m.left)) x
    exact ⟨y⟩
  obtain ⟨s, hs⟩ := exists_section_of_finite (pullback.fst a.left m.left)
  have hw : (s ≫ pullback.snd a.left m.left) ≫ B.hom = specStruct k Ω := by
    have h1 : pullback.snd a.left m.left ≫ B.hom = pullback.fst a.left m.left ≫ specStruct k Ω := by
      rw [← Over.w m, ← Category.assoc, ← pullback.condition, Category.assoc]
      have := Over.w a
      simpa using congrArg (fun t => pullback.fst a.left m.left ≫ t) this
    rw [Category.assoc, h1, ← Category.assoc, hs, Category.id_comp]
  let a' : constPts B Ω := Over.homMk (s ≫ pullback.snd a.left m.left) hw
  refine ⟨a', ?_⟩
  have h2 : a' ≫ m = a := by
    apply Over.OverMorphism.ext
    show (s ≫ pullback.snd a.left m.left) ≫ m.left = a.left
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have h3 : a' ^ n = a' ≫ m := by
    show _ = a' ≫ (𝟙 B) ^ (n : ℤ)
    rw [zpow_natCast, MonObj.comp_pow, Category.comp_id]
  rw [h3, h2]

end KLOS.Descent
end
