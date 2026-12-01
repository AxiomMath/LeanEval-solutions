module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaAux2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda

set_option maxSynthPendingDepth 3

/-!
# (S0) Point-level pairs ↔ scheme-level homomorphisms: the Yoneda direction

The theorem `exists_sch_of_ptsPair` lives here (not in `TraceSpreadYoneda.lean`) because importing
`TraceSpreadPair` and `FibreYoneda` in one file together with the `Over.pullback` group structure
makes instance synthesis time out; all pullback computations are done in
`TraceSpreadYonedaAux1/2`, and this file only uses their statements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

/-- A morphism of group objects over `Spec K` that is realised on points by multiplicative maps
is a monoid homomorphism. -/
theorem isMonHom_of_pts {K : Type u} [CommRing K] {X Y : Over (Spec (CommRingCat.of K))}
    [GrpObj X] [GrpObj Y] (ρ : X ⟶ Y)
    (ev : ∀ (R : Type u) [CommRing R] (θ : K →+* R), PtsAt X θ → PtsAt Y θ)
    (hρ : ∀ (R : Type u) [CommRing R] (θ : K →+* R) (x : PtsAt X θ), x ≫ ρ = ev R θ x)
    (hone : ∀ (R : Type u) [CommRing R] (θ : K →+* R), ev R θ 1 = 1)
    (hmul : ∀ (R : Type u) [CommRing R] (θ : K →+* R) (x y : PtsAt X θ),
      ev R θ (x * y) = ev R θ x * ev R θ y) : IsMonHom ρ := by
  refine ⟨?_, ?_⟩
  · apply hom_ext_pts
    intro R _ θ z
    have hz : z = CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
    have e1 : (z ≫ MonObj.one : PtsAt X θ) = 1 := by rw [Hom.one_def, hz]
    have e2 : (z ≫ MonObj.one : PtsAt Y θ) = 1 := by rw [Hom.one_def, hz]
    rw [← Category.assoc, e1, e2, hρ, hone]
  · apply hom_ext_pts
    intro R _ θ z
    have e1 : (z ≫ MonObj.mul : PtsAt X θ) =
        (z ≫ CartesianMonoidalCategory.fst _ _) * (z ≫ CartesianMonoidalCategory.snd _ _) := by
      rw [Hom.mul_def]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    have e2 : (z ≫ (ρ ⊗ₘ ρ) ≫ MonObj.mul : PtsAt Y θ) =
        ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) * ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) := by
      have : z ≫ (ρ ⊗ₘ ρ) = CartesianMonoidalCategory.lift
          ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ ρ) ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ ρ) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [← Category.assoc, this, Hom.mul_def]
    rw [← Category.assoc, e1, hρ, e2, hρ, hρ, hmul]

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S] (J : Over (Spec (CommRingCat.of S))) [GrpObj J]
  (B' : Over (Spec (CommRingCat.of L))) [GrpObj B']

/-- **(S0) Yoneda.** Every point-level pair is `evalSch` of a scheme-level homomorphism. -/
theorem exists_sch_of_ptsPair (P' : PtsPairData k₀ S J L B') :
    ∃ (σ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J) (_ : IsMonHom σ), ∀ {R : Type u} [CommRing R]
      (θ : L →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
      (x : PtsAt B' θ), evalSch k₀ L S J B' σ θ ψ h x = P'.τ θ ψ h x := by
  obtain ⟨ρ, hρ⟩ := exists_hom_of_pts_natTrans (Bbc k₀ L S B') (Jbc k₀ L S J)
    (fun R _ ω => etaPair P' ω) (fun ω ω' φ h x => etaPair_nat P' ω ω' φ h x)
  have hM : IsMonHom ρ := isMonHom_of_pts ρ (fun R _ ω => etaPair P' ω) hρ
    (fun R _ ω => etaPair_one P' ω) (fun R _ ω x y => etaPair_mul P' ω x y)
  exact ⟨ρ, hM, fun θ ψ h x => evalOmega_eq_tau P' ρ hρ _ (tensLift_left k₀ L S θ ψ h)
    (tensLift_right k₀ L S θ ψ h) h x⟩

end KLOS.Descent

end
