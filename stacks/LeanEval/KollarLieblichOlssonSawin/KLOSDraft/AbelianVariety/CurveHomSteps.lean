module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Albanese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomExt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FibreRigidity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomAlbMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadCore

set_option maxSynthPendingDepth 3

/-!
# The three steps behind `KLOS.Descent.curve_hom` (node C2)

Work over the generic point `F = Frac A` of the base `U = Spec A`:

* `C2b` (`curve_extend_generic`): `ψ ∘ (g × id)` on `U_C × Spec F` extends to `C_F ⟶ 𝒥_F`
  (AV-D, extension of a rational map from a smooth curve to an abelian variety).
* `C2a` (`albanese_generic`): the Jacobian universal property over `F` (`jacobian_albanese`
  applied to `C_F` with the `F`-point `c`, using `Jac(C)_F = Pic⁰(C_F)`): `Ψ = λ_F ∘ α`,
  with `λ_F : Alb_F ⟶ 𝒥_F` a homomorphism and `Alb = Jac(C)` an abelian variety over `k`.
* `C2c` (`spread_hom`): the homomorphism `λ_F` spreads to `λ : Alb × U_f ⟶ 𝒥_f`, and equalities
  of sections of `𝒥` over `A` can be tested over `F`.

Everything is stated pointwise on `k`-points, which is all `curve_hom` needs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.AV KLOS.Descent

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k A]

/-- The generic fibre of an abelian scheme is an abelian variety over `F`. -/
theorem isAbelianVariety_Jgen (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] : IsAbelianVariety (FractionRing A) (Jgen J) := by
  set x := genericPoint (Spec (CommRingCat.of A))
  obtain ⟨ε, hε, hεg⟩ := exists_iso_residueField_generic A
  obtain ⟨ψ, hψ, hψs⟩ := exists_iso_pullback J
    ((Spec (CommRingCat.of A)).fromSpecResidueField x) (genMap A) ε hεg
  let G := (Over.pullback ((Spec (CommRingCat.of A)).fromSpecResidueField x)).mapGrp.obj (.mk J)
  exact @isAbelianVariety_of_iso_base _ _ _ _ G.X (Jgen J) G.grp _ ε hε ψ hψ hψs.symm
    (IsAbelianScheme.fibre_isAbelianVariety (G := J) x)

/-- **C2b** (extension of the rational map `ψ∘(g×id)` to the whole curve over `F`). -/
theorem curve_extend_generic
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (ψ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (C : Over (Spec (CommRingCat.of k))) (_ : IsCurve k C.hom) (_ : IsProper C.hom)
    (_ : Smooth C.hom) (_ : GeometricallyIrreducible C.hom) (_ : IsProjectiveVariety k C.hom)
    (U : C.left.Opens)
    (g : (Over.mk (U.ι ≫ C.hom) : Over (Spec (CommRingCat.of k))) ⟶
      Over.mk (specStruct k R)) :
    ∃ Ψ : (baseChangeFun k (FractionRing A)).obj C ⟶ Jgen J,
      ∀ c'' : (Over.mk (specStruct k k) : Over (Spec (CommRingCat.of k))) ⟶
          Over.mk (U.ι ≫ C.hom),
        genPt J (evalAt (A := FractionRing A) (A' := FractionRing A) Ψ
            (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ (Over.homMk U.ι (by simp) : (Over.mk (U.ι ≫ C.hom) :
              Over (Spec (CommRingCat.of k))) ⟶ C)))) =
          evalAt (A := A) (A' := FractionRing A) ψ
            (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g)) := by
  rename_i hC1 hC2 hC3 hC4 hC5
  haveI := isAbelianVariety_Jgen J
  by_cases hU : Nonempty U
  swap
  · refine ⟨1, fun c'' => ?_⟩
    exact absurd ⟨c''.left (default : Spec (CommRingCat.of k))⟩ hU
  classical
  let V := pullback.fst C.hom (specStruct k (FractionRing A)) ⁻¹ᵁ U
  let α : V.toScheme ⟶ U.toScheme := pullback.fst C.hom (specStruct k (FractionRing A)) ∣_ U
  have hα : α ≫ U.ι = V.ι ≫ pullback.fst C.hom (specStruct k (FractionRing A)) :=
    morphismRestrict_ι _ _
  let β : V.toScheme ⟶ Spec (CommRingCat.of (FractionRing A)) :=
    V.ι ≫ pullback.snd C.hom (specStruct k (FractionRing A))
  have hgen : genMap A ≫ specStruct k A = specStruct k (FractionRing A) := by
    unfold genMap specStruct
    rw [← Spec.map_comp]
    congr 1
  have hg : g.left ≫ specStruct k R = U.ι ≫ C.hom := by simpa using Over.w g
  have w2 : (α ≫ g.left) ≫ specStruct k R = (β ≫ genMap A) ≫ specStruct k A := by
    rw [Category.assoc, hg, ← Category.assoc, hα, Category.assoc, Category.assoc, hgen,
      pullback.condition]
    simp [β]
  let m : V.toScheme ⟶ pullback (specStruct k R) (specStruct k A) :=
    pullback.lift (α ≫ g.left) (β ≫ genMap A) w2
  have hψ : ψ.left ≫ J.hom = pullback.snd (specStruct k R) (specStruct k A) := by
    simpa using Over.w ψ
  have w3 : (m ≫ ψ.left) ≫ J.hom = β ≫ genMap A := by
    rw [Category.assoc, hψ]
    exact pullback.lift_snd _ _ _
  let φ : V.toScheme ⟶ (Jgen J).left := pullback.lift (m ≫ ψ.left) β w3
  obtain ⟨Ψ, hΨ⟩ := exists_extend_baseChange (FractionRing A) C hC1 hC3 hC4 (Jgen J) U hU φ
    (pullback.lift_snd _ _ _)
  refine ⟨Ψ, fun c'' => ?_⟩
  let ιU : (Over.mk (U.ι ≫ C.hom) : Over (Spec (CommRingCat.of k))) ⟶ C :=
    Over.homMk U.ι (by simp)
  have ha : ∀ {X : Over (Spec (CommRingCat.of k))} (x : constPts X k),
      (constPtsMap (Algebra.ofId k (FractionRing A)) x).left =
        Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing A))) ≫ x.left := fun x => rfl
  have hpb := isPullback_morphismRestrict (pullback.fst C.hom (specStruct k (FractionRing A))) U
  let t : Spec (CommRingCat.of (FractionRing A)) ⟶ U.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing A))) ≫ c''.left
  have h1 : (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left ≫
        pullback.fst C.hom (specStruct k (FractionRing A)) =
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU)).left :=
    liftPt_left_fst (A := FractionRing A) (A' := FractionRing A) _
  have h2 : (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left ≫
        pullback.snd C.hom (specStruct k (FractionRing A)) =
      Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) (FractionRing A))) :=
    liftPt_left_snd (A := FractionRing A) (A' := FractionRing A) _
  have h3 : (liftPt (A := A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g))).left ≫
        pullback.fst (specStruct k R) (specStruct k A) =
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g)).left :=
    liftPt_left_fst (A := A) (A' := FractionRing A) _
  have h4 : (liftPt (A := A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g))).left ≫
        pullback.snd (specStruct k R) (specStruct k A) = genMap A :=
    liftPt_left_snd (A := A) (A' := FractionRing A) _
  have hlift : t ≫ U.ι = (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left ≫
        pullback.fst C.hom (specStruct k (FractionRing A)) := by
    rw [h1, ha]
    simp [t, ιU]
  let l := hpb.lift t (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left hlift
  have hl1 : l ≫ α = t := hpb.lift_fst _ _ _
  have hl2 : l ≫ V.ι = (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left := hpb.lift_snd _ _ _
  have hlm : l ≫ m = (liftPt (A := A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g))).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hl1, h3, ha]
      simp [t]
    · rw [Category.assoc, pullback.lift_snd, h4]
      simp only [β, Category.assoc]
      rw [reassoc_of% hl2, ← Category.assoc, h2]
      simp [genMap]
  apply Over.OverMorphism.ext
  show (liftPt (A := FractionRing A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ ιU))).left ≫ Ψ.left ≫ genFst J =
    (liftPt (A := A) (A' := FractionRing A)
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c'' ≫ g))).left ≫ ψ.left
  rw [← hlm, ← hl2, Category.assoc, Category.assoc, reassoc_of% hΨ]
  congr 1
  exact pullback.lift_fst (m ≫ ψ.left) β w3

end KLOS.Descent

namespace KLOS.Descent

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **C2a** (Albanese property over an extension field `F ⊇ k`): a morphism `Ψ : C_F ⟶ B` from a
pointed smooth projective curve over `k` (algebraically closed) to an abelian variety over `F`
with `Ψ(c) = 0` is `λ_F ∘ α_F` for the Jacobian `α : C ⟶ Alb = Jac(C)` (an abelian variety over
`k`) and a homomorphism `λ_F`.  Proof: `jacobian_albanese` over `F` for `C_F`, using
`Jac(C_F) = Jac(C)_F` (base change of `Pic⁰` for a curve with a `k`-point). -/
theorem albanese_generic (F : Type u) [Field F] [Algebra k F]
    (C : Over (Spec (CommRingCat.of k))) (_ : IsCurve k C.hom) (_ : IsProper C.hom)
    (_ : Smooth C.hom) (_ : GeometricallyIrreducible C.hom) (_ : IsProjectiveVariety k C.hom)
    (c : constPts C k)
    (B : Over (Spec (CommRingCat.of F))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F B]
    (Ψ : (baseChangeFun k F).obj C ⟶ B)
    (h0 : evalAt (A := F) (A' := F) Ψ (constPtsMap (Algebra.ofId k F) c) = 1) :
    ∃ (Alb : Over (Spec (CommRingCat.of k))) (_ : GrpObj Alb) (_ : IsCommMonObj Alb)
      (_ : IsAbelianVariety k Alb) (α : C ⟶ Alb)
      (lam : (baseChangeFun k F).obj Alb ⟶ B) (_ : IsMonHom lam),
      ∀ c'' : constPts C k, evalAt (A := F) (A' := F) Ψ (constPtsMap (Algebra.ofId k F) c'') =
        evalAt (A := F) (A' := F) lam (constPtsMap (Algebra.ofId k F) (c'' ≫ α)) :=
  albanese_generic_aux F C ‹_› ‹_› ‹_› ‹_› ‹_› c B Ψ h0

variable {A : Type u} [CommRing A] [Algebra k A] [IsDomain A] [Algebra.Smooth k A]

/-- **C2c** (spreading out a homomorphism from the generic point): a homomorphism
`λ_F : Alb_F ⟶ 𝒥_F` comes from a homomorphism `λ : Alb × U_f ⟶ 𝒥_f`, and an equality of a section
of `𝒥` over `A` with `λ_F(x)` at the generic point holds over `U_f`. -/
theorem spread_hom (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    [IsAbelianVariety k Alb] (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J)
    [IsMonHom lamF] :
    ∃ (f : A) (_ : f ≠ 0) (lam : (baseChangeFun k (Localization.Away f)).obj Alb ⟶ Jloc f J)
      (_ : IsMonHom lam),
      ∀ (s : PtsAt J (algebraMap A A)) (x : constPts Alb k),
        genRestrict J s = genPt J (evalAt (A := FractionRing A) (A' := FractionRing A) lamF
          (constPtsMap (Algebra.ofId k (FractionRing A)) x)) →
        restrictPt f J s = locPt f J (evalAt (A' := Localization.Away f) lam
          (constPtsMap (Algebra.ofId k (Localization.Away f)) x)) := by
  haveI : Algebra.FiniteType k A := inferInstance
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨f, hf, lam, hlam, hcore⟩ := Spread.spread_core J Alb lamF
  exact ⟨f, hf, lam, hlam, fun s x h => Spread.spread_pts J Alb lamF f hf lam hcore s x h⟩

/-- `genPt` is injective: a morphism into the base change `𝒥_F` is determined by its
projection to `𝒥` (and the structure map). -/
theorem genPt_injective (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    Function.Injective (genPt J) := by
  intro p q h
  have h1 : p.left ≫ genFst J = q.left ≫ genFst J := congrArg (fun m => m.left) h
  have hp : p.left ≫ (Jgen J).hom = 𝟙 _ := by
    have := Over.w p
    simpa [← Spec.map_id] using this
  have hq : q.left ≫ (Jgen J).hom = 𝟙 _ := by
    have := Over.w q
    simpa [← Spec.map_id] using this
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h1
  · exact hp.trans hq.symm

theorem genPt_one (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : genPt J 1 = 1 := by
  apply Over.OverMorphism.ext
  have h := unit_pullback_left_fst (genMap A) J
  simp only [genPt, genFst, Hom.one_def, Over.comp_left, Over.homMk_left, Category.assoc]
  erw [Category.assoc, h]
  change Spec.map _ ≫ _ ≫ _ = Spec.map _ ≫ _
  simp [genMap]

theorem genRestrict_evalAt {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    {X : Over (Spec (CommRingCat.of k))} (ψ : (baseChangeFun k A).obj X ⟶ J) (a : constPts X k) :
    genRestrict J (evalAt (A' := A) ψ (constPtsMap (Algebra.ofId k A) a)) =
      evalAt (A' := FractionRing A) ψ (constPtsMap (Algebra.ofId k (FractionRing A)) a) := by
  let ρ : A →ₐ[k] FractionRing A := IsScalarTower.toAlgHom k A (FractionRing A)
  have hρ : ρ.toRingHom.comp (algebraMap A A) = algebraMap A (FractionRing A) := by ext; simp [ρ]
  have := evalAt_natural (A' := A) (A'' := FractionRing A) ρ hρ ψ (constPtsMap (Algebra.ofId k A) a)
  rw [constPtsMap_comp, show ρ.comp (Algebra.ofId k A) = Algebra.ofId k (FractionRing A) from
    Subsingleton.elim _ _] at this
  exact this

/-- **`curve_hom`** (one curve step), assembled from `C2b`, `C2a`, `C2c`.  Same statement as
`KLOS.Descent.curve_hom` (`TraceK.lean`). -/
theorem curve_hom'
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (ψ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (w₀ w : constPts (Over.mk (specStruct k R)) k) (hj : CurveJoined (k := k) R w₀ w)
    (h0 : evalAt (A' := A) ψ (constPtsMap (Algebra.ofId k A) w₀) = 1) :
    ∃ (f : A) (_ : f ≠ 0) (Alb : Over (Spec (CommRingCat.of k))) (_ : GrpObj Alb)
      (_ : IsCommMonObj Alb) (_ : AlgebraicGeometry.IsAbelianVariety k Alb)
      (lam : (baseChangeFun k (Localization.Away f)).obj Alb ⟶ Jloc f J) (_ : IsMonHom lam)
      (x : constPts Alb k),
      restrictPt f J (evalAt (A' := A) ψ (constPtsMap (Algebra.ofId k A) w)) =
        locPt f J (evalAt (A' := Localization.Away f) lam
          (constPtsMap (Algebra.ofId k (Localization.Away f)) x)) := by
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5, U, g, c, c', hcw, hcw'⟩ := hj
  let ιU : (Over.mk (U.ι ≫ C.hom) : Over (Spec (CommRingCat.of k))) ⟶ C :=
    Over.homMk U.ι (by simp)
  obtain ⟨Ψ, hΨ⟩ := curve_extend_generic J R ψ C hC1 hC2 hC3 hC4 hC5 U g
  haveI := isAbelianVariety_Jgen J
  have hF : ∀ a : constPts (Over.mk (specStruct k R)) k,
      evalAt (A' := FractionRing A) ψ (constPtsMap (Algebra.ofId k (FractionRing A)) a) =
        genRestrict J (evalAt (A' := A) ψ (constPtsMap (Algebra.ofId k A) a)) :=
    fun a => (genRestrict_evalAt ψ a).symm
  have h0F : evalAt (A := FractionRing A) (A' := FractionRing A) Ψ
      (constPtsMap (Algebra.ofId k (FractionRing A)) (c ≫ ιU)) = 1 := by
    apply genPt_injective
    rw [hΨ c, hcw, hF, h0, genPt_one, map_one]
  obtain ⟨Alb, i1, i2, i3, α, lamF, hlamF, hpt⟩ :=
    albanese_generic (FractionRing A) C hC1 hC2 hC3 hC4 hC5 (c ≫ ιU) (Jgen J) Ψ h0F
  obtain ⟨f, hf, lam, hlam, hspec⟩ := spread_hom J Alb lamF
  refine ⟨f, hf, Alb, i1, i2, i3, lam, hlam, c' ≫ ιU ≫ α, ?_⟩
  refine hspec _ _ ?_
  rw [← hF, ← hcw', ← hΨ c', hpt]
  rfl

end KLOS.Descent

end
