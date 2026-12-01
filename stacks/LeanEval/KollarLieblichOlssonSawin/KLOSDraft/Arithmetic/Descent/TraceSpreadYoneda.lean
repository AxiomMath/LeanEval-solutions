module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaAux1

set_option maxSynthPendingDepth 3

/-!
# (S0) Point-level pairs ↔ scheme-level homomorphisms

`PtsPairData k₀ S J L B'` is the functor-of-points form of a homomorphism
`τ : B' ×_L Spec(L ⊗_{k₀} S) ⟶ J ×_S Spec(L ⊗_{k₀} S)` of group schemes over `Spec (L ⊗_{k₀} S)`.
This file shows the two notions are equivalent (Yoneda, using `exists_hom_of_pts_natTrans`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent


variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S]


variable (J : Over (Spec (CommRingCat.of S))) [GrpObj J] (B' : Over (Spec (CommRingCat.of L)))
  [GrpObj B']

/-- `B' ×_L Spec (L ⊗ S)`. -/
abbrev Bbc : Over (Spec (CommRingCat.of (L ⊗[k₀] S))) :=
  BbcG (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L) (B := S)) B'

/-- `J ×_S Spec (L ⊗ S)`. -/
abbrev Jbc : Over (Spec (CommRingCat.of (L ⊗[k₀] S))) :=
  JbcG (Algebra.TensorProduct.includeRight (R := k₀) (A := L) (B := S)).toRingHom J

/-- The ring map `L ⊗_{k₀} S → R` induced by `θ : L → R`, `ψ : S → R` agreeing on `k₀`. -/
def tensLift {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) : L ⊗[k₀] S →+* R :=
  letI : Algebra k₀ R := (θ.comp (algebraMap k₀ L)).toAlgebra
  (Algebra.TensorProduct.lift (R := k₀) (S := k₀) ({ toRingHom := θ, commutes' := fun _ => rfl } :
    L →ₐ[k₀] R) ({ toRingHom := ψ, commutes' := fun a => (RingHom.congr_fun h a).symm } :
    S →ₐ[k₀] R) fun _ _ => Commute.all _ _).toRingHom

theorem tensLift_left {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) :
    (tensLift k₀ L S θ ψ h).comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)) = θ := by
  ext x; simp [tensLift]

theorem tensLift_right {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) :
    (tensLift k₀ L S θ ψ h).comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom = ψ := by
  ext x; simp [tensLift]

theorem tensLift_unique {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) (ω : L ⊗[k₀] S →+* R)
    (hθ : ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)) = θ)
    (hψ : ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom = ψ) :
    ω = tensLift k₀ L S θ ψ h := by
  have key : ∀ t : L ⊗[k₀] S, ω t = tensLift k₀ L S θ ψ h t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a b =>
      have e : a ⊗ₜ[k₀] b = (a ⊗ₜ[k₀] (1 : S)) * ((1 : L) ⊗ₜ[k₀] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, map_mul]
      congr 1
      · have := RingHom.congr_fun hθ a
        have h2 := RingHom.congr_fun (tensLift_left k₀ L S θ ψ h) a
        simp only [RingHom.comp_apply] at this h2
        rw [Algebra.TensorProduct.includeLeftRingHom_apply] at this h2
        exact this.trans h2.symm
      · have := RingHom.congr_fun hψ b
        have h2 := RingHom.congr_fun (tensLift_right k₀ L S θ ψ h) b
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this h2
        exact this.trans h2.symm
  exact RingHom.ext key

/-- The evaluation of a morphism `σ : B'_{L⊗S} ⟶ J_{L⊗S}` on `R`-points: an `R`-point `x` of `B'`
over `θ : L → R`, together with `ψ : S → R` agreeing with `θ` on `k₀`, gives the point
`(x, Spec(θ ⊗ ψ)) : Spec R ⟶ B'_{L⊗S}` and its image under `σ` followed by the projection to `J`. -/
def evalSch (σ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J) {R : Type u} [CommRing R] (θ : L →+* R)
    (ψ : S →+* R) (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) :
    PtsAt B' θ → PtsAt J ψ :=
  evalOmega _ _ B' J σ (tensLift k₀ L S θ ψ h) (tensLift_left k₀ L S θ ψ h)
    (tensLift_right k₀ L S θ ψ h)

/-- `evalSch` is multiplicative when `σ` is a homomorphism. -/
theorem evalSch_mul (σ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J) [IsMonHom σ] {R : Type u} [CommRing R]
    (θ : L →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
    (x y : PtsAt B' θ) :
    evalSch k₀ L S J B' σ θ ψ h (x * y) =
      evalSch k₀ L S J B' σ θ ψ h x * evalSch k₀ L S J B' σ θ ψ h y :=
  evalOmega_mul _ _ B' J σ _ _ _ x y

/-- naturality of `evalSch` in the ring. -/
theorem evalSch_nat (σ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J) {R R' : Type u} [CommRing R] [CommRing R']
    (θ : L →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
    (ρ : R →+* R') (θ' : L →+* R') (ψ' : S →+* R') (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ = ψ')
    (h' : θ'.comp (algebraMap k₀ L) = ψ'.comp (algebraMap k₀ S)) (x : PtsAt B' θ) :
    evalSch k₀ L S J B' σ θ' ψ' h' (PtsAt.map B' ρ hθ x) =
      PtsAt.map J ρ hψ (evalSch k₀ L S J B' σ θ ψ h x) :=
  evalOmega_nat _ _ B' J σ _ _ _ ρ (tensLift k₀ L S θ' ψ' h')
    (tensLift_unique k₀ L S θ' ψ' h' _ (by rw [RingHom.comp_assoc, tensLift_left]; exact hθ)
      (by rw [RingHom.comp_assoc, tensLift_right]; exact hψ)) _ _ hθ hψ x

/-- A scheme-level homomorphism gives a point-level pair. -/
def ptsPairOfSch (σ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J) [IsMonHom σ] : PtsPairData k₀ S J L B' where
  τ θ ψ h := 
    { toFun := evalSch k₀ L S J B' σ θ ψ h
      map_one' := evalOmega_one _ _ B' J σ _ _ _
      map_mul' := evalSch_mul k₀ L S J B' σ θ ψ h }
  nat θ ψ h ρ θ' ψ' hθ hψ h' x := evalSch_nat k₀ L S J B' σ θ ψ h ρ θ' ψ' hθ hψ h' x

end KLOS.Descent

end
