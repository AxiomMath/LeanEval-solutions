module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadPtsAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict

set_option maxSynthPendingDepth 3

/-!
# From a family of point homomorphisms on a stage `Aj` of `K'` to a point-level pair over `S`

(auxiliary for `exists_pair_data`; see `blueprint/B-descent-E123glue.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent
  KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Descent.E123

section Stage

variable {F Fb R₀ S Aj : Type u} [Field F] [Field Fb] [CommRing R₀] [CommRing S] [CommRing Aj]
  [Algebra F Fb] [Algebra F R₀] [Algebra F S] [Algebra R₀ S] [IsScalarTower F R₀ S]

/-- `Fb ⊗_F R₀ → Fb ⊗_F S`. -/
abbrev tensIncl (F Fb R₀ S : Type u) [Field F] [Field Fb] [CommRing R₀] [CommRing S]
    [Algebra F Fb] [Algebra F R₀] [Algebra F S] [Algebra R₀ S] [IsScalarTower F R₀ S] :
    Fb ⊗[F] R₀ →+* Fb ⊗[F] S :=
  (Algebra.TensorProduct.map (AlgHom.id F Fb) (IsScalarTower.toAlgHom F R₀ S)).toRingHom

variable (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B']
  (𝒜₀ : Over (Spec (CommRingCat.of R₀))) [GrpObj 𝒜₀]
  (a : Fb ⊗[F] R₀ →+* Aj) (κ : Aj →+* Fb ⊗[F] S) (hκa : κ.comp a = tensIncl F Fb R₀ S)
  (τ : ∀ {T : Type u} [CommRing T] (ω : Aj →+* T),
    PtsAt (BbcG (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B')
      (ω.comp a) →*
    PtsAt (BbcG (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom 𝒜₀)
      (ω.comp a))
  (hτ : ∀ {T T' : Type u} [CommRing T] [CommRing T'] (ω : Aj →+* T) (ρ : T →+* T')
    (ω' : Aj →+* T') (h : ρ.comp ω = ω')
    (x : PtsAt (BbcG (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B')
      (ω.comp a)),
    τ ω' (PtsAt.map _ ρ (ringHom_comp_comp_eq _ h) x) =
      PtsAt.map _ ρ (ringHom_comp_comp_eq _ h) (τ ω x))

omit [GrpObj B'] [GrpObj 𝒜₀] in
include hκa in
theorem stage_left {T : Type u} [CommRing T] (θ : Fb →+* T) (ψ : S →+* T)
    (h : θ.comp (algebraMap F Fb) = ψ.comp (algebraMap F S)) :
    (((tensLift F Fb S θ ψ h).comp κ).comp a).comp
      (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θ := by
  rw [show ((tensLift F Fb S θ ψ h).comp κ).comp a = (tensLift F Fb S θ ψ h).comp (tensIncl F Fb R₀ S) by
    rw [RingHom.comp_assoc, hκa], RingHom.comp_assoc]
  have : (tensIncl F Fb R₀ S).comp
      (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) =
      Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := S) := by
    ext b; simp [tensIncl]
  rw [this, tensLift_left]

omit [GrpObj B'] [GrpObj 𝒜₀] in
include hκa in
theorem stage_right {T : Type u} [CommRing T] (θ : Fb →+* T) (ψ : S →+* T)
    (h : θ.comp (algebraMap F Fb) = ψ.comp (algebraMap F S)) :
    (((tensLift F Fb S θ ψ h).comp κ).comp a).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom =
      ψ.comp (algebraMap R₀ S) := by
  rw [show ((tensLift F Fb S θ ψ h).comp κ).comp a = (tensLift F Fb S θ ψ h).comp (tensIncl F Fb R₀ S) by
    rw [RingHom.comp_assoc, hκa], RingHom.comp_assoc]
  have : (tensIncl F Fb R₀ S).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom =
      ((Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := S)).toRingHom).comp
        (algebraMap R₀ S) := by
    ext b; simp [tensIncl]
  rw [this, ← RingHom.comp_assoc, tensLift_right]

theorem stageEv_mul {T : Type u} [CommRing T] (ω : Aj →+* T) {θB : Fb →+* T} {θJ : R₀ →+* T}
    (hL : (ω.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB)
    (hR : (ω.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ)
    (x y : PtsAt B' θB) :
    pullProj (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom
        𝒜₀ (ω.comp a) hR (τ ω (pullLift
          (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B' (ω.comp a) hL
          (x * y))) =
      pullProj (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom
        𝒜₀ (ω.comp a) hR (τ ω (pullLift
          (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B' (ω.comp a) hL x)) *
      pullProj (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom
        𝒜₀ (ω.comp a) hR (τ ω (pullLift
          (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B' (ω.comp a) hL y)) := by
  simp only [pullLift_mul, map_mul, pullProj_mul]

/-- Evaluation of the stage family at a ring map `ω : Aj → T`, as a map `B'(θ_B) → 𝒜₀(θ_J)`. -/
def stageEv {T : Type u} [CommRing T] (ω : Aj →+* T) {θB : Fb →+* T} {θJ : R₀ →+* T}
    (hL : (ω.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB)
    (hR : (ω.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ) :
    PtsAt B' θB →* PtsAt 𝒜₀ θJ :=
  MonoidHom.mk'
    (fun x => pullProj (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom
      𝒜₀ (ω.comp a) hR (τ ω (pullLift
        (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) B' (ω.comp a) hL x)))
    (stageEv_mul B' 𝒜₀ a τ ω hL hR)

theorem stageEv_congr {T : Type u} [CommRing T] (ω₁ ω₂ : Aj →+* T) (e : ω₁ = ω₂)
    {θB : Fb →+* T} {θJ : R₀ →+* T}
    (hL₁ : (ω₁.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB)
    (hR₁ : (ω₁.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ)
    (hL₂ : (ω₂.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB)
    (hR₂ : (ω₂.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ)
    (x : PtsAt B' θB) :
    stageEv B' 𝒜₀ a τ ω₁ hL₁ hR₁ x = stageEv B' 𝒜₀ a τ ω₂ hL₂ hR₂ x := by
  subst e; rfl

include hτ in
theorem stageEv_nat {T T' : Type u} [CommRing T] [CommRing T'] (ω : Aj →+* T) (ρ : T →+* T')
    (ω' : Aj →+* T') (hω : ρ.comp ω = ω') {θB : Fb →+* T} {θJ : R₀ →+* T}
    {θB' : Fb →+* T'} {θJ' : R₀ →+* T'}
    (hL : (ω.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB)
    (hR : (ω.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ)
    (hL' : (ω'.comp a).comp (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R₀)) = θB')
    (hR' : (ω'.comp a).comp (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R₀)).toRingHom = θJ')
    (hρB : ρ.comp θB = θB') (hρJ : ρ.comp θJ = θJ') (x : PtsAt B' θB) :
    stageEv B' 𝒜₀ a τ ω' hL' hR' (PtsAt.map B' ρ hρB x) =
      PtsAt.map 𝒜₀ ρ hρJ (stageEv B' 𝒜₀ a τ ω hL hR x) := by
  subst hω
  have hρ : ρ.comp (ω.comp a) = (ρ.comp ω).comp a := by rw [RingHom.comp_assoc]
  simp only [stageEv, MonoidHom.mk'_apply]
  rw [pullLift_map _ B' (ω.comp a) hL ρ ((ρ.comp ω).comp a) hρ θB' hL' hρB x,
    hτ ω ρ (ρ.comp ω) rfl, pullProj_map _ 𝒜₀ (ω.comp a) hR ρ ((ρ.comp ω).comp a) hρ θJ' hR' hρJ]

include hτ in
theorem pairOfStage_nat {T T' : Type u} [CommRing T] [CommRing T'] (θ : Fb →+* T) (ψ : S →+* T)
    (h : θ.comp (algebraMap F Fb) = ψ.comp (algebraMap F S)) (ρ : T →+* T')
    (θ' : Fb →+* T') (ψ' : S →+* T') (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ = ψ')
    (h' : θ'.comp (algebraMap F Fb) = ψ'.comp (algebraMap F S)) (x : PtsAt B' θ) :
    (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ S)) rfl).symm.toMonoidHom.comp
      (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ' ψ' h').comp κ) (stage_left a κ hκa θ' ψ' h')
        (stage_right a κ hκa θ' ψ' h')) (PtsAt.map B' ρ hθ x) =
    PtsAt.map (restrictGrpObj S 𝒜₀) ρ hψ
      ((restrictPts' 𝒜₀ ψ (ψ.comp (algebraMap R₀ S)) rfl).symm.toMonoidHom.comp
        (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ ψ h).comp κ) (stage_left a κ hκa θ ψ h)
          (stage_right a κ hκa θ ψ h)) x) := by
  have hρ : ρ.comp (tensLift F Fb S θ ψ h) = tensLift F Fb S θ' ψ' h' :=
    tensLift_unique F Fb S θ' ψ' h' _ (by rw [RingHom.comp_assoc, tensLift_left]; exact hθ)
      (by rw [RingHom.comp_assoc, tensLift_right]; exact hψ)
  have hω : ρ.comp ((tensLift F Fb S θ ψ h).comp κ) = (tensLift F Fb S θ' ψ' h').comp κ := by
    rw [← hρ, RingHom.comp_assoc]
  have hρJ : ρ.comp (ψ.comp (algebraMap R₀ S)) = ψ'.comp (algebraMap R₀ S) := by
    rw [← hψ, RingHom.comp_assoc]
  have h1 : (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ S)) rfl).symm
      (PtsAt.map 𝒜₀ ρ hρJ (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ ψ h).comp κ)
        (stage_left a κ hκa θ ψ h) (stage_right a κ hκa θ ψ h) x)) =
      PtsAt.map (restrictGrpObj S 𝒜₀) ρ hψ ((restrictPts' 𝒜₀ ψ (ψ.comp (algebraMap R₀ S)) rfl).symm
        (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ ψ h).comp κ)
          (stage_left a κ hκa θ ψ h) (stage_right a κ hκa θ ψ h) x)) := by
    apply (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ S)) rfl).injective
    rw [MulEquiv.apply_symm_apply,
      restrictPts'_map 𝒜₀ rfl rfl ρ hψ hρJ, MulEquiv.apply_symm_apply]
  show (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ S)) rfl).symm
      (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ' ψ' h').comp κ) (stage_left a κ hκa θ' ψ' h')
        (stage_right a κ hκa θ' ψ' h') (PtsAt.map B' ρ hθ x)) = _
  rw [stageEv_nat B' 𝒜₀ a τ hτ _ ρ _ hω (stage_left a κ hκa θ ψ h) (stage_right a κ hκa θ ψ h)
    (stage_left a κ hκa θ' ψ' h') (stage_right a κ hκa θ' ψ' h') hθ hρJ x, h1]
  rfl


/-- The point-level pair over `S` attached to a stage family. -/
def pairOfStage : PtsPairData F S (restrictGrpObj S 𝒜₀) Fb B' where
  τ := fun {T} _ θ ψ h =>
    (restrictPts' 𝒜₀ ψ (ψ.comp (algebraMap R₀ S)) rfl).symm.toMonoidHom.comp
      (stageEv B' 𝒜₀ a τ ((tensLift F Fb S θ ψ h).comp κ) (stage_left a κ hκa θ ψ h)
        (stage_right a κ hκa θ ψ h))
  nat := fun {T T'} _ _ θ ψ h ρ θ' ψ' hθ hψ h' x =>
    pairOfStage_nat B' 𝒜₀ a κ hκa τ hτ θ ψ h ρ θ' ψ' hθ hψ h' x

end Stage

end KLOS.Descent.E123

end
