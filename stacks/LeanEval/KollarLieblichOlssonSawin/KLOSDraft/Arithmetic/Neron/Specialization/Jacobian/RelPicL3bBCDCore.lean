module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCDDefs

set_option maxSynthPendingDepth 3

/-!
# Steps B, C, D of `badLocus_isConstructible`

Notation: `Y = Spec B`, `𝒥_B = restrictGrpObj B 𝒥`, `S = 𝒥_B ×_Y 𝒥_B`, `T_S = T_B ×_Y S`,
`N = g₁^*PB - g₂^*PB ∈ Pic T_S` (`gᵢ : T_S → T_B ×_Y 𝒥_B` via the i-th projection of `S`).

* (B) `N` has degree `0` on every fibre of `T_S → S`;
* (C) the bad locus is the image in `Spec B` of `Z ∖ Δ`, `Z = {s | N|_{T_s} = 0}` (closed by leaf A),
  `Δ` the diagonal;
* (D) Chevalley.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Topology
  Stacks.SheafOfModules KLOS.Neron.Spec

universe u

namespace KLOS.Neron.Spec.R2.BCD

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

section Pts

variable {L : Type u} [Field L] (β : P.cov.B →+* L)
  (b b' : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B)))

/-- The `L`-point of `𝒥_B` attached to a point of `𝒥` over `β ∘ ψ₀`. -/
def tilde : Spec (CommRingCat.of L) ⟶ (JB P).left := ((restrictPts 𝒥 β).symm b).left

theorem tilde_w : tilde P β b ≫ (JB P).hom = Spec.map (CommRingCat.ofHom β) := by
  exact Over.w ((restrictPts 𝒥 β).symm b)

/-- The `L`-point `(b, b')` of `S`. -/
def uPair : Spec (CommRingCat.of L) ⟶ SS P :=
  pullback.lift (tilde P β b) (tilde P β b') ((tilde_w P β b).trans (tilde_w P β b').symm)

theorem uPair_sY : uPair P β b b' ≫ sY P = Spec.map (CommRingCat.ofHom β) := by
  simp only [uPair, sY, pullback.lift_fst_assoc]
  exact tilde_w P β b

/-- The map `T_L ⟶ T_S` attached to `(b, b')`. -/
def vPair : baseFibre c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ⟶ TS P :=
  pullback.lift (clsAux c' π β) (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ≫ uPair P β b b') (by
    rw [Category.assoc, uPair_sY]
    exact (pullback.lift_snd _ _ _))

theorem vPair_fst : vPair P β b b' ≫ pullback.fst _ _ = clsAux c' π β :=
  pullback.lift_fst _ _ _

theorem vPair_snd : vPair P β b b' ≫ (pullback.snd _ _ : TS P ⟶ SS P) =
    baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ≫ uPair P β b b' :=
  pullback.lift_snd _ _ _

theorem g1_fst : g1 P ≫ pullback.fst _ _ = (pullback.fst _ _ : TS P ⟶ _) :=
  pullback.lift_fst _ _ _

theorem g1_snd : g1 P ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst (JB P).hom (JB P).hom :=
  pullback.lift_snd _ _ _

theorem g2_fst : g2 P ≫ pullback.fst _ _ = (pullback.fst _ _ : TS P ⟶ _) :=
  pullback.lift_fst _ _ _

theorem g2_snd : g2 P ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd (JB P).hom (JB P).hom :=
  pullback.lift_snd _ _ _

theorem clsMap_fst : clsMap c' π 𝒥 β b ≫ pullback.fst _ _ = clsAux c' π β :=
  pullback.lift_fst _ _ _

theorem clsMap_snd : clsMap c' π 𝒥 β b ≫ pullback.snd _ _ =
    baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ≫ tilde P β b :=
  pullback.lift_snd _ _ _

theorem uPair_fst : uPair P β b b' ≫ pullback.fst _ _ = tilde P β b := pullback.lift_fst _ _ _

theorem uPair_snd : uPair P β b b' ≫ pullback.snd _ _ = tilde P β b' := pullback.lift_snd _ _ _

theorem vPair_g1 : vPair P β b b' ≫ g1 P = clsMap c' π 𝒥 β b := by
  apply pullback.hom_ext
  · rw [Category.assoc, g1_fst, vPair_fst, clsMap_fst]
  · rw [Category.assoc, g1_snd, ← Category.assoc, vPair_snd, Category.assoc, uPair_fst,
      clsMap_snd]

theorem vPair_g2 : vPair P β b b' ≫ g2 P = clsMap c' π 𝒥 β b' := by
  apply pullback.hom_ext
  · rw [Category.assoc, g2_fst, vPair_fst, clsMap_fst]
  · rw [Category.assoc, g2_snd, ← Category.assoc, vPair_snd, Category.assoc, uPair_snd,
      clsMap_snd]

theorem pullback_vPair_Nb :
    pullbackPicardHom (vPair P β b b') (Nb P) = cls c' π 𝒥 P.PB β b - cls c' π 𝒥 P.PB β b' := by
  have e1 := pullbackPicardHom_comp_apply (vPair P β b b') (g1 P) P.PB
  have e2 := pullbackPicardHom_comp_apply (vPair P β b b') (g2 P) P.PB
  have e3 := map_sub (pullbackPicardHom (vPair P β b b')) (pullbackPicardHom (g1 P) P.PB)
    (pullbackPicardHom (g2 P) P.PB)
  have e4 : cls c' π 𝒥 P.PB β b = pullbackPicardHom (vPair P β b b' ≫ g1 P) P.PB := by
    unfold cls; rw [vPair_g1]
  have e5 : cls c' π 𝒥 P.PB β b' = pullbackPicardHom (vPair P β b b' ≫ g2 P) P.PB := by
    unfold cls; rw [vPair_g2]
  unfold Nb
  exact e3.trans ((congrArg₂ (· - ·) e1.symm e2.symm).trans (congrArg₂ (· - ·) e4 e5).symm)

theorem isPullback_clsAux :
    IsPullback (clsAux c' π β) (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
      (relπ c' π (algebraMap (Localization.Away f') P.cov.B))
      (Spec.map (CommRingCat.ofHom β)) := by
  have hout : IsPullback (baseFibreι c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
      (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))) π
      (Spec.map (CommRingCat.ofHom β) ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away f') P.cov.B)) ≫ c'.ι)) := by
    have e : Spec.map (CommRingCat.ofHom β) ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away f') P.cov.B)) ≫ c'.ι) =
        Spec.map (CommRingCat.ofHom (β.comp (algebraMap (Localization.Away f') P.cov.B))) ≫ c'.ι := by
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    rw [e]
    exact IsPullback.of_hasPullback _ _
  have e : clsAux c' π β ≫ (pullback.fst _ _ : relFibre c' π (algebraMap (Localization.Away f') P.cov.B) ⟶ T) =
      baseFibreι c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) :=
    pullback.lift_fst _ _ _
  refine IsPullback.of_right (h₁₂ := (pullback.fst _ _ : relFibre c' π (algebraMap (Localization.Away f') P.cov.B) ⟶ T))
    (v₁₂ := relπ c' π (algebraMap (Localization.Away f') P.cov.B)) ?_ ?_
    (IsPullback.of_hasPullback _ _)
  · rw [e]; exact hout
  · exact pullback.lift_snd _ _ _

theorem isPullback_vPair :
    IsPullback (vPair P β b b')
      (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B))) (fS P)
      (uPair P β b b') := by
  have hr : IsPullback (pullback.fst _ _ : TS P ⟶ relFibre c' π (algebraMap (Localization.Away f') P.cov.B))
      (fS P) (relπ c' π (algebraMap (Localization.Away f') P.cov.B)) (sY P) :=
    IsPullback.of_hasPullback _ _
  have hout : IsPullback (vPair P β b b' ≫ (pullback.fst _ _ : TS P ⟶ relFibre c' π (algebraMap (Localization.Away f') P.cov.B)))
      (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
      (relπ c' π (algebraMap (Localization.Away f') P.cov.B))
      (uPair P β b b' ≫ sY P) := by
    rw [vPair_fst, uPair_sY]; exact isPullback_clsAux P β
  exact IsPullback.of_right hout (vPair_snd P β b b') hr

theorem exists_pair (u : Spec (CommRingCat.of L) ⟶ SS P) :
    ∃ (β : P.cov.B →+* L)
      (b b' : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))),
      uPair P β b b' = u := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective.{u} (u ≫ sY P)
  have hφ' : Spec.map (CommRingCat.ofHom φ.hom) = u ≫ sY P := hφ
  have w1 : (u ≫ pullback.fst _ _) ≫ (JB P).hom = Spec.map (CommRingCat.ofHom φ.hom) := by
    rw [hφ', Category.assoc]; rfl
  have w2 : (u ≫ pullback.snd _ _) ≫ (JB P).hom = Spec.map (CommRingCat.ofHom φ.hom) := by
    rw [hφ', Category.assoc]; simp only [sY, ← pullback.condition]
  refine ⟨φ.hom, restrictPts 𝒥 φ.hom (Over.homMk (u ≫ pullback.fst _ _) w1),
    restrictPts 𝒥 φ.hom (Over.homMk (u ≫ pullback.snd _ _) w2), ?_⟩
  apply pullback.hom_ext
  · rw [uPair_fst]; simp [tilde]
  · rw [uPair_snd]; simp [tilde]

end Pts

/-- A minimal prime of a flat algebra over a domain contracts to `0`. -/
theorem under_eq_bot_of_mem_minimalPrimes' {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [Module.Flat R B] {q : Ideal B}
    (hq : q ∈ minimalPrimes B) : q.comap (algebraMap R B) = ⊥ := by
  haveI : q.IsPrime := hq.1.1
  haveI : Algebra.HasGoingDown R B := Algebra.HasGoingDown.of_flat
  haveI : (⊥ : Ideal R).IsPrime := inferInstance
  haveI : q.LiesOver (q.under R) := ⟨rfl⟩
  obtain ⟨P, hPq, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := R) (p := ⊥)
    (q := q.under R) q bot_le
  have : q ≤ P := hq.2 ⟨hP, bot_le⟩ hPq
  have hPq' : P = q := le_antisymm hPq this
  subst hPq'
  exact hPo.over.symm

/-- If `ker β` is a minimal prime of `B` then `β ∘ ψ₀` is injective. -/
theorem injective_of_ker_minimal {L : Type u} [Field L] (β : P.cov.B →+* L)
    (hker : RingHom.ker β ∈ minimalPrimes P.cov.B) :
    Function.Injective (β.comp (algebraMap (Localization.Away f') P.cov.B)) := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI : IsDomain (Localization.Away f') := isDomain_away hf'
  have ha : P.cov.a ≠ 0 := P.cov.ha
  haveI : IsDomain (Localization.Away P.cov.a) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : Module.Flat (Localization.Away P.cov.a) P.cov.B := inferInstance
  have hinjA : Function.Injective (algebraMap (Localization.Away f') (Localization.Away P.cov.a)) :=
    IsLocalization.injective (Localization.Away P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hbot := under_eq_bot_of_mem_minimalPrimes' (R := Localization.Away P.cov.a) hker
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : algebraMap (Localization.Away f') P.cov.B x ∈ RingHom.ker β := hx
  have h2 : algebraMap (Localization.Away P.cov.a) P.cov.B
      (algebraMap (Localization.Away f') (Localization.Away P.cov.a) x) ∈ RingHom.ker β := by
    rwa [← IsScalarTower.algebraMap_apply]
  have h3 : algebraMap (Localization.Away f') (Localization.Away P.cov.a) x ∈
      (RingHom.ker β).comap (algebraMap (Localization.Away P.cov.a) P.cov.B) := h2
  rw [hbot, Ideal.mem_bot] at h3
  exact (injective_iff_map_eq_zero _).1 hinjA x h3

theorem lft_specB :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f') P.cov.B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap (Localization.Away f') P.cov.B)
  haveI : Algebra.FiniteType (Localization.Away f') (Localization.Away P.cov.a) := inferInstance
  haveI : Algebra.FiniteType (Localization.Away P.cov.a) P.cov.B := inferInstance
  exact RingHom.finiteType_algebraMap.2 (Algebra.FiniteType.trans (S := Localization.Away P.cov.a) inferInstance inferInstance)

theorem ker_eq_of_point {L : Type u} [Field L] (β : P.cov.B →+* L)
    (u : Spec (CommRingCat.of L) ⟶ SS P) (hβ : u ≫ sY P = Spec.map (CommRingCat.ofHom β))
    (x : SS P) (hx : u.base (IsLocalRing.closedPoint L) = x) :
    RingHom.ker β = ((sY P).base x).asIdeal := by
  have h1 : (sY P).base (u.base (IsLocalRing.closedPoint L)) =
      (Spec.map (CommRingCat.ofHom β)).base (IsLocalRing.closedPoint L) :=
    congrArg (fun t => t.base (IsLocalRing.closedPoint L)) hβ
  rw [hx] at h1
  rw [h1]
  show RingHom.ker β = Ideal.comap β (IsLocalRing.maximalIdeal L)
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

/-- The residue field of a point of a scheme locally of finite type over `Spec A` is essentially of
finite type over `A`. -/
theorem essFT_transfer {A K K' : Type u} [CommRing A] [CommRing K] [CommRing K'] (φ : A →+* K)
    (φ' : A →+* K') (e : K ≃+* K') (h : e.toRingHom.comp φ = φ') (h' : EssFT φ') : EssFT φ := by
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  let f : K ≃ₐ[A] K' := AlgEquiv.ofRingEquiv (f := e) (fun a => by
    show e (φ a) = φ' a
    rw [← h]; rfl)
  exact (Algebra.EssFiniteType.iff_of_algEquiv f).2 h'

theorem essFT_of_point {X : Scheme.{u}} {A : Type u} [CommRing A] (g : X ⟶ Spec (CommRingCat.of A))
    [LocallyOfFiniteType g] (x : X) (φ : A →+* X.residueField x)
    (hφ : Spec.map (CommRingCat.ofHom φ) = X.fromSpecResidueField x ≫ g) : EssFT φ := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨y, hy⟩ : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hxW
  subst hy
  obtain ⟨ψ', hψ'⟩ := Spec.map_surjective (hW.fromSpec ≫ g)
  have hft : ψ'.hom.FiniteType := by
    haveI : LocallyOfFiniteType (Spec.map ψ') := by rw [hψ']; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have e1 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField hW.fromSpec y
  have e2 := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField Γ(X, W) y
  have key : Spec.map (CommRingCat.ofHom φ ≫ Scheme.Hom.residueFieldMap hW.fromSpec y) =
      Spec.map (ψ' ≫ CommRingCat.ofHom (algebraMap Γ(X, W) y.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso Γ(X, W) y).inv) := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, e2, hφ, hψ', ← Category.assoc, ← Category.assoc, e1]
  have key' : CommRingCat.ofHom φ ≫ Scheme.Hom.residueFieldMap hW.fromSpec y =
      ψ' ≫ CommRingCat.ofHom (algebraMap Γ(X, W) y.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso Γ(X, W) y).inv := Spec.map_injective key
  haveI : IsIso (Scheme.Hom.residueFieldMap hW.fromSpec y) := inferInstance
  let eiso := asIso (Scheme.Hom.residueFieldMap hW.fromSpec y) ≪≫ Scheme.Spec.residueFieldIso Γ(X, W) y
  refine essFT_transfer φ ((algebraMap Γ(X, W) y.asIdeal.ResidueField).comp ψ'.hom)
    eiso.commRingCatIsoToRingEquiv ?_ ?_
  · ext a
    calc _ = (Scheme.Spec.residueFieldIso Γ(X, W) y).hom
          ((CommRingCat.ofHom φ ≫ Scheme.Hom.residueFieldMap hW.fromSpec y).hom a) := rfl
      _ = (Scheme.Spec.residueFieldIso Γ(X, W) y).hom
          ((ψ' ≫ CommRingCat.ofHom (algebraMap Γ(X, W) y.asIdeal.ResidueField) ≫
            (Scheme.Spec.residueFieldIso Γ(X, W) y).inv).hom a) := by rw [key']
      _ = _ := by
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        exact (Scheme.Spec.residueFieldIso Γ(X, W) y).inv_hom_id_apply _
  · refine essFT_comp ψ'.hom _ ?_ ?_
    · letI := ψ'.hom.toAlgebra
      haveI : Algebra.FiniteType A Γ(X, W) := hft
      exact Algebra.EssFiniteType.of_finiteType _ _
    · exact (RingHom.essFiniteType_algebraMap).2 (instEssFiniteTypeResidueField _)

end Setup

end KLOS.Neron.Spec.R2.BCD

end
