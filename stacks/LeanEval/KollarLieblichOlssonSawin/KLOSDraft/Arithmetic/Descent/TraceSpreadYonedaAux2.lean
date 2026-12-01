module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda

set_option maxSynthPendingDepth 3

/-!
# (S0) Yoneda step, auxiliary: the natural transformation attached to a point-level pair

`etaPair P'` is the family of maps `Bbc(ω) → Jbc(ω)` built from `P'.τ` (via `pullProj`/`pullLift`).
It is natural and multiplicative; if `ρ` realises it then `evalOmega ρ` recovers `P'.τ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S] (J : Over (Spec (CommRingCat.of S))) [GrpObj J]
  (B' : Over (Spec (CommRingCat.of L))) [GrpObj B']

theorem etaCompat {R : Type u} [CommRing R] (ω : L ⊗[k₀] S →+* R) :
    ((ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀))).comp (algebraMap k₀ L)) =
      ((ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom).comp
        (algebraMap k₀ S)) := by
  ext a
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply]
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]

variable {k₀ L S J B'}

/-- The natural family `Bbc(ω) → Jbc(ω)` attached to a point-level pair. -/
def etaPair (P' : PtsPairData k₀ S J L B') {R : Type u} [CommRing R] (ω : L ⊗[k₀] S →+* R)
    (x : PtsAt (Bbc k₀ L S B') ω) : PtsAt (Jbc k₀ L S J) ω :=
  pullLift _ J ω rfl (P'.τ _ _ (etaCompat k₀ L S ω) (pullProj _ B' ω rfl x))

theorem etaPair_mul (P' : PtsPairData k₀ S J L B') {R : Type u} [CommRing R]
    (ω : L ⊗[k₀] S →+* R) (x y : PtsAt (Bbc k₀ L S B') ω) :
    etaPair P' ω (x * y) = etaPair P' ω x * etaPair P' ω y := by
  simp only [etaPair, pullProj_mul, map_mul, pullLift_mul]

theorem etaPair_one (P' : PtsPairData k₀ S J L B') {R : Type u} [CommRing R]
    (ω : L ⊗[k₀] S →+* R) : etaPair P' ω (1 : PtsAt (Bbc k₀ L S B') ω) = 1 := by
  simp only [etaPair, pullProj_one, map_one, pullLift_one]

theorem etaPair_nat (P' : PtsPairData k₀ S J L B') {R R' : Type u} [CommRing R] [CommRing R']
    (ω : L ⊗[k₀] S →+* R) (ω' : L ⊗[k₀] S →+* R') (φ : R →+* R') (h : φ.comp ω = ω')
    (x : PtsAt (Bbc k₀ L S B') ω) :
    etaPair P' ω' (PtsAt.map _ φ h x) = PtsAt.map _ φ h (etaPair P' ω x) := by
  subst h
  unfold etaPair
  rw [pullProj_map _ B' ω rfl φ _ rfl _ rfl (by rw [RingHom.comp_assoc]),
    P'.nat _ _ (etaCompat k₀ L S ω) φ _ _ (by rw [RingHom.comp_assoc]) (by rw [RingHom.comp_assoc])
      (etaCompat k₀ L S (φ.comp ω)), ]
  exact pullLift_map _ J ω rfl φ _ rfl _ rfl (by rw [RingHom.comp_assoc]) _

theorem evalOmega_eq_tau (P' : PtsPairData k₀ S J L B') (ρ : Bbc k₀ L S B' ⟶ Jbc k₀ L S J)
    (hρ : ∀ (R : Type u) [CommRing R] (ω : L ⊗[k₀] S →+* R) (x : PtsAt (Bbc k₀ L S B') ω),
      x ≫ ρ = etaPair P' ω x)
    {R : Type u} [CommRing R] (ω : L ⊗[k₀] S →+* R) {θ : L →+* R} (hθ : ω.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := k₀)) = θ) {ψ : S →+* R}
    (hψ : ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom = ψ)
    (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S)) (x : PtsAt B' θ) :
    evalOmega _ _ B' J ρ ω hθ hψ x = P'.τ θ ψ h x := by
  subst hθ hψ
  simp only [evalOmega, hρ, etaPair, pullProj_pullLift]

end KLOS.Descent

end
