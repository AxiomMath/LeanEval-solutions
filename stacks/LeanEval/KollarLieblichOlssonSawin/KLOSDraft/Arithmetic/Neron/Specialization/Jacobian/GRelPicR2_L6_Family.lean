module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_FamGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_FamAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_GenMain

set_option maxSynthPendingDepth 3

/-!
# L6 (family): `cls_eq_of_generic_family` from the L5 core over a regular domain `D`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.Neron.Spec.R2.L6 (exists_domain_factor_reg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The core: over a regular domain `D` with maps `B → D`, `S → D` (the latter injective and
essentially of finite type), generic equality gives equality at every field point of `D`. -/
theorem family_core (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) {S : Type u} [CommRing S]
    (ψS : Ab' →+* S)
    (x : (ringFibre c' π ψS).picardGroup) (σ : PtsAt 𝒥 ψS)
    (hgen : ∀ {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
      (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS),
      Function.Injective δ → EssFT δ →
      clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
        pullbackPicardHom (ringFibreMap c' π ψS δ) x)
    {D : Type u} [CommRing D] [IsDomain D] [IsRegularRing D]
    (φB : P.cov.B →+* D) (φS : S →+* D)
    (hS : φS.comp ψS = φB.comp (algebraMap (Ab') P.cov.B))
    (hinj : Function.Injective φS) (hess : EssFT φS)
    {M : Type u} [Field M] (ρ : D →+* M) {γ : P.cov.B →+* M} {δ : S →+* M}
    (e1 : ρ.comp φB = γ) (e2 : ρ.comp φS = δ)
    (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS) :
    clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
      pullbackPicardHom (ringFibreMap c' π ψS δ) x := by
  subst e1 e2
  letI : Algebra (Ab') D := (φS.comp ψS).toAlgebra
  have hN := fun {M' : Type u} [Field M'] (ρ' : D →+* M') =>
    NFam_restrict c' π 𝒥 φB ψS φS hS P.PB x σ ρ'
  have h0 : pullbackPicardHom (clsAux c' π (algebraMap D (FractionRing D)))
      (NFam c' π 𝒥 φB ψS φS hS P.PB x σ) = 0 := by
    rw [hN (algebraMap D (FractionRing D)), sub_eq_zero]
    exact hgen ((algebraMap D (FractionRing D)).comp φB) ((algebraMap D (FractionRing D)).comp φS)
      (by rw [RingHom.comp_assoc, ← hS, RingHom.comp_assoc])
      ((IsFractionRing.injective D (FractionRing D)).comp hinj)
      (essFT_comp _ _ hess (essFT_algebraMap_fractionRing D))
  have h1 := fibre_trivial_of_generic_ring h c' D (NFam c' π 𝒥 φB ψS φS hS P.PB x σ) h0 ρ
  rw [hN ρ, sub_eq_zero] at h1
  exact h1


open TensorProduct in
/-- **(EXT-4), proved.** -/
theorem cls_eq_of_generic_family_proof (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (ψS : Ab' →+* S) (hu : IsUnit (ψS P.cov.a))
    (x : (ringFibre c' π ψS).picardGroup) (σ : PtsAt 𝒥 ψS)
    (hgen : ∀ {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
      (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS),
      Function.Injective δ → EssFT δ →
      clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
        pullbackPicardHom (ringFibreMap c' π ψS δ) x)
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
    (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
      pullbackPicardHom (ringFibreMap c' π ψS δ) x := by
  set a := P.cov.a with ha
  set B := P.cov.B with hB
  let ι : Localization.Away a →+* S := IsLocalization.Away.lift a (g := ψS) hu
  have hι : ι.comp (algebraMap (Ab') (Localization.Away a)) = ψS :=
    IsLocalization.Away.lift_comp a hu
  letI : Algebra (Localization.Away a) S := ι.toAlgebra
  have hcomm : γ.comp (algebraMap (Localization.Away a) B) = δ.comp ι := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hι, ← hγ,
      ← IsScalarTower.algebraMap_eq]
  letI : Algebra (Localization.Away a) M := (δ.comp ι).toAlgebra
  let δa : S →ₐ[Localization.Away a] M := { δ with commutes' := fun r => rfl }
  let γa : B →ₐ[Localization.Away a] M :=
    { γ with commutes' := fun r => congrArg (fun m => m r) hcomm }
  let γW : S ⊗[Localization.Away a] B →+* M :=
    (Algebra.TensorProduct.lift δa γa (fun _ _ => Commute.all _ _)).toRingHom
  have hW : Algebra.Etale S (S ⊗[Localization.Away a] B) := inferInstance
  obtain ⟨D, _, _, _, _, hFT, q, γ', hq, hγ', hinjD⟩ :=
    exists_domain_factor_reg (A₀ := S) (S ⊗[Localization.Away a] B) γW
  let φB : B →+* D := q.toRingHom.comp
    (Algebra.TensorProduct.includeRight : B →ₐ[Localization.Away a] S ⊗[Localization.Away a] B).toRingHom
  let φS : S →+* D := algebraMap S D
  have hqL : ∀ s : S, q (s ⊗ₜ[Localization.Away a] (1 : B)) = φS s := by
    intro s
    have : s ⊗ₜ[Localization.Away a] (1 : B) = algebraMap S (S ⊗[Localization.Away a] B) s := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [this]; exact q.commutes s
  have hqR : ∀ b : B, q ((1 : S) ⊗ₜ[Localization.Away a] b) = φB b := fun b => rfl
  have hS : φS.comp ψS = φB.comp (algebraMap (Ab') B) := by
    ext y
    have e1 : ψS y = algebraMap (Localization.Away a) S (algebraMap (Ab')
        (Localization.Away a) y) := (congrArg (fun m => m y) hι).symm
    have e2 : algebraMap (Ab') B y =
        algebraMap (Localization.Away a) B (algebraMap (Ab') (Localization.Away a) y) :=
      IsScalarTower.algebraMap_apply (Ab') (Localization.Away a) B y
    show φS (ψS y) = φB (algebraMap (Ab') B y)
    rw [e1, e2, ← hqL, ← hqR]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := B),
      TensorProduct.smul_tmul]
  have hessD : EssFT φS := by
    have heq : (algebraMap S D).toAlgebra = ‹Algebra S D› :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    unfold EssFT
    rw [heq]
    exact Algebra.EssFiniteType.of_finiteType S D
  have e1 : γ'.comp φB = γ := by
    ext b
    have := congrArg (fun m => m ((1 : S) ⊗ₜ[Localization.Away a] b)) hγ'
    simpa [γW, φB, γa] using this
  have e2 : γ'.comp φS = δ := by
    ext s
    have := congrArg (fun m => m (s ⊗ₜ[Localization.Away a] (1 : B))) hγ'
    show γ' (φS s) = δ s
    rw [← hqL]
    simpa [γW, δa] using this
  exact family_core h P ψS x σ hgen φB φS hS hinjD hessD γ' e1 e2 hγ

end KLOS.Neron.Spec.G.R2.L6

end
