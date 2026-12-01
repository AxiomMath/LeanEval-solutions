module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceC4Core

set_option maxSynthPendingDepth 3

/-!
# Bridge for the constant-pair step (C4) of the trace argument

Auxiliary constructions comparing morphisms out of `V ×ₖ B` and `V ×ₖ U`, with `V = Spec R` and
`B` a group scheme over `k`, to the data used in the generic-point argument of the Lang–Néron
descent: the equaliser-type closed set `Zset`, the schemes `PP`, `mapV`, `mapB`, the maps `mq`
attached to points, and the morphisms `FF`, `GG`. The culminating statement passes from a dense set of
`k`-points of a smooth `k`-domain `R` to its generic point.

## Main results
* `KLOS.Descent.generic_point_lift` : over an algebraically closed field of characteristic `0`,
  if `Φ` evaluated at a dense set of `k`-points of `R` agrees with the trace `τ` of constant
  points, then `Φ` at the generic point `R → Ω` is the trace `traceAt B J τ b'` of some
  `Ω`-point `b'`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent.C4

variable {k : Type u} [Field k]

/-- the set of `isClosed_agree`. -/
def Zset {P U J : Scheme.{u}} (p : P ⟶ Spec (.of k)) (u : U ⟶ Spec (.of k))
    (j : J ⟶ U) [IsSeparated j] (F G : pullback p u ⟶ J)
    (hF : F ≫ j = pullback.snd p u) (hG : G ≫ j = pullback.snd p u) : Set P.carrier :=
  {x : P.carrier | ∀ y : (pullback p u).carrier, (pullback.fst p u).base y = x →
      (pullback.lift F G (hF.trans hG.symm)).base y ∈ Set.range (pullback.diagonal j).base}

theorem agree_of_mem {P U J : Scheme.{u}} (p : P ⟶ Spec (.of k)) (u : U ⟶ Spec (.of k))
    (j : J ⟶ U) [IsSeparated j] (F G : pullback p u ⟶ J)
    (hF : F ≫ j = pullback.snd p u) (hG : G ≫ j = pullback.snd p u)
    {T : Scheme.{u}} [IsReduced T] (m : T ⟶ pullback p u)
    (hm : ∀ t : T.carrier, (m ≫ pullback.fst p u).base t ∈ Zset p u j F G hF hG) :
    m ≫ F = m ≫ G := by
  have hr : Set.range (m ≫ pullback.lift F G (hF.trans hG.symm)).base ⊆
      Set.range (pullback.diagonal j).base := by
    rintro _ ⟨t, rfl⟩
    exact hm t _ rfl
  obtain ⟨l, hl⟩ := exists_lift_of_isClosedImmersion (pullback.diagonal j) _ hr
  have h1 : m ≫ F = l := by
    have := congrArg (· ≫ pullback.fst j j) hl
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id] at this
    rw [pullback.lift_fst] at this
    exact this.symm
  have h2 : m ≫ G = l := by
    have := congrArg (· ≫ pullback.snd j j) hl
    simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id] at this
    rw [pullback.lift_snd] at this
    exact this.symm
  rw [h1, h2]

theorem mem_of_section {P U J : Scheme.{u}} (p : P ⟶ Spec (.of k)) (u : U ⟶ Spec (.of k))
    (j : J ⟶ U) [IsSeparated j] (F G : pullback p u ⟶ J)
    (hF : F ≫ j = pullback.snd p u) (hG : G ≫ j = pullback.snd p u)
    (xp : Spec (.of k) ⟶ P) (hx : xp ≫ p = 𝟙 _) (s : U ⟶ pullback p u)
    (hs1 : s ≫ pullback.fst p u = u ≫ xp) (hs2 : s ≫ pullback.snd p u = 𝟙 U)
    (h : s ≫ F = s ≫ G) : xp.base default ∈ Zset p u j F G hF hG := by
  intro y hy
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := xp)
    (g := pullback.fst p u) default y hy.symm
  set w := pullback.snd xp (pullback.fst p u) with hwdef
  have e : (w ≫ pullback.snd p u) ≫ u = pullback.fst xp (pullback.fst p u) := by
    rw [Category.assoc, ← pullback.condition (f := p) (g := u), ← Category.assoc,
      ← pullback.condition (f := xp) (g := pullback.fst p u), Category.assoc, hx, Category.comp_id]
  have hw : w = (w ≫ pullback.snd p u) ≫ s := by
    apply pullback.hom_ext
    · rw [Category.assoc, hs1, ← Category.assoc, e]
      exact (pullback.condition (f := xp) (g := pullback.fst p u)).symm
    · rw [Category.assoc, hs2, Category.assoc, Category.comp_id]
  have hs : s ≫ pullback.lift F G (hF.trans hG.symm) = (s ≫ F) ≫ pullback.diagonal j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      rw [pullback.lift_fst]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      rw [pullback.lift_snd, h]
  have key : w ≫ pullback.lift F G (hF.trans hG.symm) =
      (w ≫ pullback.snd p u ≫ s ≫ F) ≫ pullback.diagonal j := by
    conv_lhs => rw [hw]
    rw [Category.assoc, Category.assoc, hs]
    simp only [Category.assoc]
  refine ⟨(w ≫ pullback.snd p u ≫ s ≫ F) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← key, Scheme.Hom.comp_apply, hz2]

end KLOS.Descent.C4

namespace KLOS.Descent

open C4

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  (R : Type u) [CommRing R] [Algebra k R] (B : Over (Spec (CommRingCat.of k)))

theorem specStruct_comp {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A']
    [IsScalarTower k A A'] :
    Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ specStruct k A = specStruct k A' := by
  simp only [specStruct]
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [IsScalarTower.algebraMap_apply k A A']

theorem specStruct_self : specStruct k k = 𝟙 _ := by
  simp [specStruct]

/-- `P = V ×ₖ B`. -/
abbrev PP : Scheme.{u} := pullback (specStruct k R) B.hom

/-- `P ⟶ Spec k`. -/
abbrev pp : PP R B ⟶ Spec (.of k) := pullback.fst (specStruct k R) B.hom ≫ specStruct k R

/-- `P ×ₖ U ⟶ V ×ₖ U`. -/
def mapV : pullback (pp R B) (specStruct k A) ⟶ pullback (specStruct k R) (specStruct k A) :=
  pullback.map _ _ _ _ (pullback.fst (specStruct k R) B.hom) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- `P ×ₖ U ⟶ B ×ₖ U`. -/
def mapB : pullback (pp R B) (specStruct k A) ⟶ pullback B.hom (specStruct k A) :=
  pullback.map _ _ _ _ (pullback.snd (specStruct k R) B.hom) (𝟙 _) (𝟙 _)
    (by simp [pullback.condition]) (by simp)

/-- `Spec A' ⟶ P ×ₖ U` attached to `q : Spec A' ⟶ P`. -/
def mq {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    (q : Spec (.of A') ⟶ PP R B) (hq : q ≫ pp R B = specStruct k A') :
    Spec (.of A') ⟶ pullback (pp R B) (specStruct k A) :=
  pullback.lift q (Spec.map (CommRingCat.ofHom (algebraMap A A'))) (by
    rw [hq, specStruct_comp])

theorem mq_mapV {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    (q : Spec (.of A') ⟶ PP R B) (hq : q ≫ pp R B = specStruct k A')
    (aV : constPts (Over.mk (specStruct k R)) A') (hV : aV.left = q ≫ pullback.fst _ _) :
    mq (A := A) R B q hq ≫ mapV R B = (liftPt (A := A) aV).left := by
  apply pullback.hom_ext
  · rw [show (liftPt (A := A) aV).left ≫ pullback.fst (specStruct k R) (specStruct k A) = aV.left from liftPt_left_fst aV, hV, mapV, Category.assoc, pullback.map_fst, mq, ← Category.assoc,
      pullback.lift_fst]
  · rw [show (liftPt (A := A) aV).left ≫ pullback.snd (specStruct k R) (specStruct k A) = Spec.map (CommRingCat.ofHom (algebraMap A A')) from liftPt_left_snd aV, mapV, Category.assoc, pullback.map_snd, mq, ← Category.assoc,
      pullback.lift_snd, Category.comp_id]

theorem mq_mapB {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    (q : Spec (.of A') ⟶ PP R B) (hq : q ≫ pp R B = specStruct k A')
    (aB : constPts B A') (hB : aB.left = q ≫ pullback.snd _ _) :
    mq (A := A) R B q hq ≫ mapB R B = (liftPt (A := A) aB).left := by
  apply pullback.hom_ext
  · rw [show (liftPt (A := A) aB).left ≫ pullback.fst B.hom (specStruct k A) = aB.left from liftPt_left_fst aB, hB, mapB, Category.assoc, pullback.map_fst, mq, ← Category.assoc,
      pullback.lift_fst]
  · rw [show (liftPt (A := A) aB).left ≫ pullback.snd B.hom (specStruct k A) = Spec.map (CommRingCat.ofHom (algebraMap A A')) from liftPt_left_snd aB, mapB, Category.assoc, pullback.map_snd, mq, ← Category.assoc,
      pullback.lift_snd, Category.comp_id]

theorem specStruct_alghom {A₁ A₂ : Type u} [CommRing A₁] [Algebra k A₁] [CommRing A₂]
    [Algebra k A₂] (f : A₁ →ₐ[k] A₂) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ specStruct k A₁ = specStruct k A₂ := by
  simp only [specStruct]
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

/-- `F = (fst × U) ≫ Φ`. -/
def FF {J : Over (Spec (CommRingCat.of A))}
    (Φ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J) :
    pullback (pp R B) (specStruct k A) ⟶ J.left := mapV R B ≫ Φ.left

/-- `G = (snd × U) ≫ τ`. -/
def GG {J : Over (Spec (CommRingCat.of A))} (τ : (baseChangeFun k A).obj B ⟶ J) :
    pullback (pp R B) (specStruct k A) ⟶ J.left := mapB R B ≫ τ.left

theorem FF_hom {J : Over (Spec (CommRingCat.of A))}
    (Φ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J) :
    FF R B Φ ≫ J.hom = pullback.snd (pp R B) (specStruct k A) := by
  rw [FF, Category.assoc, (Over.w Φ : Φ.left ≫ J.hom = pullback.snd (specStruct k R) (specStruct k A))]
  simp [mapV]

theorem GG_hom {J : Over (Spec (CommRingCat.of A))} (τ : (baseChangeFun k A).obj B ⟶ J) :
    GG R B τ ≫ J.hom = pullback.snd (pp R B) (specStruct k A) := by
  rw [GG, Category.assoc, (Over.w τ : τ.left ≫ J.hom = pullback.snd B.hom (specStruct k A))]
  simp [mapB]

theorem constPtsMap_left {X : Over (Spec (CommRingCat.of k))} {A₁ A₂ : Type u} [CommRing A₁]
    [Algebra k A₁] [CommRing A₂] [Algebra k A₂] (f : A₁ →ₐ[k] A₂) (a : constPts X A₁) :
    (constPtsMap f a).left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a.left := rfl

theorem eval_eq_iff {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (Φ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (τ : (baseChangeFun k A).obj B ⟶ J)
    {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    (q : Spec (.of A') ⟶ PP R B) (hq : q ≫ pp R B = specStruct k A')
    (aV : constPts (Over.mk (specStruct k R)) A') (hV : aV.left = q ≫ pullback.fst _ _)
    (aB : constPts B A') (hB : aB.left = q ≫ pullback.snd _ _) :
    evalAt (A' := A') Φ aV = evalAt (A' := A') τ aB ↔
      mq (A := A) R B q hq ≫ FF R B Φ = mq (A := A) R B q hq ≫ GG R B τ := by
  unfold FF GG
  rw [← Category.assoc, ← Category.assoc, mq_mapV R B q hq aV hV, mq_mapB R B q hq aB hB]
  constructor
  · intro h
    have := congrArg (fun f => f.left) h
    simpa [evalAt] using this
  · intro h
    apply Over.OverMorphism.ext
    simpa [evalAt] using h

theorem generic_point_lift [IsAlgClosed k] [CharZero k] [IsDomain A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J)
    (hτ : IsConstantPair (Over.mk (specStruct k A)) J B τ)
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (ω : R →ₐ[k] Ω) (hω : Function.Injective ω)
    (Φ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (S : Set (R →ₐ[k] k)) (hS : ∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∃ b : constPts B k,
      evalAt (A' := A) Φ
        (constPtsMap (Algebra.ofId k A) (constPtsMap ρ (𝟙 (Over.mk (specStruct k R))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) b)) :
    ∃ b' : constPts B Ω,
      evalAt (A' := TensorProduct k A Ω) Φ
          (constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Ω))
            (constPtsMap ω (𝟙 (Over.mk (specStruct k R))))) = traceAt B J τ b' := by
  classical
  haveI : IsProper B.hom := hτ.abelianVariety.toIsProper
  have hF := FF_hom R B Φ
  have hG := GG_hom R B τ
  have hZ : IsClosed (Zset (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG) :=
    isClosed_agree (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG
  have hpt' : ∀ ρ ∈ S, ∃ x ∈ Zset (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG,
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) B.hom).base x
        = (Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (default : (Spec (.of k)).carrier) := by
    intro ρ hρ
    obtain ⟨b0, hb0⟩ := hpt ρ hρ
    have hb0w : b0.left ≫ B.hom = 𝟙 _ := by
      exact (Over.w b0).trans specStruct_self
    have hρw : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ specStruct k R = 𝟙 _ := by
      rw [specStruct_alghom ρ, specStruct_self]
    let xp : Spec (.of k) ⟶ PP R B := pullback.lift (Spec.map (CommRingCat.ofHom ρ.toRingHom))
      b0.left (by rw [hρw, hb0w]; rfl)
    have hx : xp ≫ pp R B = 𝟙 _ := by
      have h1 : xp ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom ρ.toRingHom) :=
        pullback.lift_fst _ _ _
      show xp ≫ (pullback.fst _ _ ≫ specStruct k R) = _
      rw [← Category.assoc, h1]
      exact hρw
    have hq : (specStruct k A ≫ xp) ≫ pp R B = specStruct k A := by
      rw [Category.assoc, hx, Category.comp_id]
    refine ⟨xp.base default, ?_, ?_⟩
    · refine mem_of_section (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG xp hx
        (mq (A := A) R B (specStruct k A ≫ xp) hq) ?_ ?_ ?_
      · exact pullback.lift_fst _ _ _
      · rw [mq, pullback.lift_snd]; exact spec_algebraMap_self
      · have hV : (constPtsMap (Algebra.ofId k A)
            (constPtsMap ρ (𝟙 (Over.mk (specStruct k R))))).left =
            (specStruct k A ≫ xp) ≫ pullback.fst (specStruct k R) B.hom := by
          rw [constPtsMap_left, constPtsMap_left, Category.assoc,
            show xp ≫ pullback.fst (specStruct k R) B.hom =
              Spec.map (CommRingCat.ofHom ρ.toRingHom) from pullback.lift_fst _ _ _]
          rfl
        have hB : (constPtsMap (Algebra.ofId k A) b0).left =
            (specStruct k A ≫ xp) ≫ pullback.snd (specStruct k R) B.hom := by
          rw [constPtsMap_left, Category.assoc,
            show xp ≫ pullback.snd (specStruct k R) B.hom = b0.left from pullback.lift_snd _ _ _]
          rfl
        exact (eval_eq_iff R B Φ τ (specStruct k A ≫ xp) hq _ hV _ hB).1 hb0
    · show (pullback.fst (specStruct k R) B.hom) (xp default) = _
      rw [← Scheme.Hom.comp_apply,
        show xp ≫ pullback.fst (specStruct k R) B.hom =
          Spec.map (CommRingCat.ofHom ρ.toRingHom) from pullback.lift_fst _ _ _]
  obtain ⟨β, h', hmem⟩ := exists_point_of_dense R B.left B.hom
    (Zset (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG) hZ S hS hpt' Ω ω hω
  set ptΩ : Spec (.of Ω) ⟶ PP R B := pullback.lift (Spec.map (CommRingCat.ofHom ω.toRingHom)) β h'.1
    with hptΩ
  have hβw : β ≫ B.hom = specStruct k Ω := by
    rw [← h'.1]
    exact specStruct_alghom ω
  let b' : constPts B Ω := Over.homMk β hβw
  refine ⟨b', ?_⟩
  let inc := Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Ω)
  let q : Spec (.of (TensorProduct k A Ω)) ⟶ PP R B :=
    Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ ptΩ
  have h1 : ptΩ ≫ pullback.fst (specStruct k R) B.hom = Spec.map (CommRingCat.ofHom ω.toRingHom) :=
    pullback.lift_fst _ _ _
  have h2 : ptΩ ≫ pullback.snd (specStruct k R) B.hom = β := pullback.lift_snd _ _ _
  have hq : q ≫ pp R B = specStruct k (TensorProduct k A Ω) := by
    show (Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ ptΩ) ≫
      (pullback.fst (specStruct k R) B.hom ≫ specStruct k R) = _
    rw [Category.assoc, ← Category.assoc ptΩ, h1, specStruct_alghom ω, specStruct_alghom inc]
  have hV : (constPtsMap inc (constPtsMap ω (𝟙 (Over.mk (specStruct k R))))).left =
      q ≫ pullback.fst (specStruct k R) B.hom := by
    show _ = (Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ ptΩ) ≫ _
    rw [constPtsMap_left, constPtsMap_left, Category.assoc, h1]
    rfl
  have hB : (constPtsMap inc b').left = q ≫ pullback.snd (specStruct k R) B.hom := by
    show _ = (Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ ptΩ) ≫ _
    rw [constPtsMap_left, Category.assoc, h2]
    rfl
  unfold traceAt
  rw [eval_eq_iff R B Φ τ q hq _ hV _ hB]
  haveI : IsReduced (TensorProduct k A Ω) := PerfectField.isReduced_tensorProduct k A Ω
  refine agree_of_mem (pp R B) (specStruct k A) J.hom (FF R B Φ) (GG R B τ) hF hG
    (mq (A := A) R B q hq) ?_
  intro t
  have e : mq (A := A) R B q hq ≫ pullback.fst (pp R B) (specStruct k A) = q := pullback.lift_fst _ _ _
  rw [e]
  have : (Spec.map (CommRingCat.ofHom inc.toRingHom)) t = default := Subsingleton.elim _ _
  show ptΩ ((Spec.map (CommRingCat.ofHom inc.toRingHom)) t) ∈ _
  rw [this]
  exact hmem

end KLOS.Descent

end
