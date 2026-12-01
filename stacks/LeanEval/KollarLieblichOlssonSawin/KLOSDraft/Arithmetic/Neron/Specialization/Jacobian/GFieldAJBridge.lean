module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FibreDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.DegreeIso

set_option maxSynthPendingDepth 3

/-!
# Bridge from `CurveAJ` to `FieldAJ` (proof of `exists_fieldAJ`, JD-b)

* `mem_picDegZero_pullback_iff`: `picDegZero` is invariant under pullback along an isomorphism of
  `L`-schemes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G

theorem mem_picDegZero_pullback_iff {L : Type u} [Field L] {X Y : Scheme.{u}}
    (e : Y ⟶ X) [IsIso e] (s : X ⟶ Spec (CommRingCat.of L)) (t : Y ⟶ Spec (CommRingCat.of L))
    (h : e ≫ s = t) (x : X.picardGroup) :
    pullbackPicardHom e x ∈ picDegZero t ↔ x ∈ picDegZero s := by
  subst h
  have hdim : topologicalKrullDim Y = topologicalKrullDim X :=
    (Scheme.homeoOfIso (asIso e)).isHomeomorph.topologicalKrullDim_eq
  simp only [picDegZero, AddSubgroup.mem_iInf]
  constructor
  · intro H hp hd
    haveI := hp
    have hY : topologicalKrullDim Y ≤ 1 := hdim ▸ hd
    have := H inferInstance hY
    rw [AddMonoidHom.mem_ker] at this ⊢
    rw [KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass] at this
    rw [← this]
    exact (Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso L s e hd hY x).symm
  · intro H hp hd
    haveI := hp
    haveI : IsProper s := by
      have : IsProper (inv e ≫ (e ≫ s)) := inferInstance
      simpa using this
    have hX : topologicalKrullDim X ≤ 1 := hdim ▸ hd
    have := H inferInstance hX
    rw [AddMonoidHom.mem_ker] at this ⊢
    rw [KLOS.Lsim.pullbackPicardHom_eq_schemePullbackClass]
    rw [← this]
    exact (Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso L s e hX hd x)

theorem pullbackPicardHom_pullbackPicardHom_inv {X Y : Scheme.{u}} (e : Y ≅ X) (x : Y.picardGroup) :
    pullbackPicardHom e.hom (pullbackPicardHom e.inv x) = x := by
  rw [← pullbackPicardHom_comp_apply, Iso.hom_inv_id, pullbackPicardHom_id]; rfl

theorem pullbackPicardHom_inv_pullbackPicardHom {X Y : Scheme.{u}} (e : Y ≅ X) (y : X.picardGroup) :
    pullbackPicardHom e.inv (pullbackPicardHom e.hom y) = y := by
  rw [← pullbackPicardHom_comp_apply, Iso.inv_hom_id, pullbackPicardHom_id]; rfl

/-- Transport of degree-zero classes along an isomorphism of `L`-schemes `e : Y ≅ X`. -/
def picDegZeroEquiv {L : Type u} [Field L] {X Y : Scheme.{u}} (e : Y ≅ X)
    (s : X ⟶ Spec (CommRingCat.of L)) (t : Y ⟶ Spec (CommRingCat.of L)) (h : e.hom ≫ s = t) :
    Multiplicative (picDegZero s) ≃* Multiplicative (picDegZero t) where
  toFun x := Multiplicative.ofAdd ⟨pullbackPicardHom e.hom ((Multiplicative.toAdd x : picDegZero s) : X.picardGroup),
    (mem_picDegZero_pullback_iff e.hom s t h _).2 (Multiplicative.toAdd x).2⟩
  invFun y := Multiplicative.ofAdd ⟨pullbackPicardHom e.inv ((Multiplicative.toAdd y : picDegZero t) : Y.picardGroup),
    (mem_picDegZero_pullback_iff e.hom s t h _).1 (by
      rw [pullbackPicardHom_pullbackPicardHom_inv]; exact (Multiplicative.toAdd y).2)⟩
  left_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact pullbackPicardHom_inv_pullbackPicardHom e _
  right_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact pullbackPicardHom_pullbackPicardHom_inv e _
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact map_add (pullbackPicardHom e.hom) _ _

section Fibre

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U)

/-- `(T_κ)_L ≅ T_{φ ∘ κ}`: base change of the generic-type fibre `T_κ → Spec K` along `φ : K → L`
is the fibre at `φ ∘ κ`. -/
def fibreExtIso {K L : Type u} [Field K] [Field L] (κ : Ab →+* K) (φ : K →+* L) :
    pullback (pullback.snd π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι))
      (Spec.map (CommRingCat.ofHom φ)) ≅
      pullback π (Spec.map (CommRingCat.ofHom (φ.comp κ)) ≫ c.ι) :=
  Iso.trans (pullbackLeftPullbackSndIso π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)
      (Spec.map (CommRingCat.ofHom φ)))
    (pullback.congrHom rfl (by rw [← Category.assoc, ← Spec.map_comp]; rfl))

theorem fibreExtIso_hom_comp {K L : Type u} [Field K] [Field L] (κ : Ab →+* K)
    (φ : K →+* L) :
    (fibreExtIso c π κ φ).hom ≫ pullback.snd π (Spec.map (CommRingCat.ofHom (φ.comp κ)) ≫ c.ι) =
      pullback.snd (pullback.snd π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι))
        (Spec.map (CommRingCat.ofHom φ)) := by
  unfold fibreExtIso
  simp only [Iso.trans_hom, Category.assoc]
  erw [pullback.congrHom_hom]
  simp

end Fibre

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The generic-type fibre `T_κ → Spec K` of a `Setting` is a smooth projective geometrically
connected curve over `K`. -/
theorem baseFibre_hyps_bridge (h : GSetting k Cb U T cb j π) {K : Type u} [Field K]
    (y : Spec (CommRingCat.of K) ⟶ U) :
    SmoothOfRelativeDimension 1 (pullback.snd π y) ∧ IsProjectiveMorphism (pullback.snd π y) ∧
      KLOS.Neron.GeomConnectedFibres (pullback.snd π y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π y) h.smooth
  · exact h.projective.baseChange _
  · intro L _ z
    haveI : ConnectedSpace ((pullback π (z ≫ y) : Scheme.{u}) : Type u) := h.connected L _
    let e := Scheme.homeoOfIso (pullbackLeftPullbackSndIso π y z)
    exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous

/-- **JD-b** (`exists_fieldAJ`): the Abel–Jacobi data of the generic fibre, from the curve-intrinsic
`exists_curveAJ` applied to `T_κ → Spec K`, `K = Frac k[X]_f`. -/
theorem exists_fieldAJ_of_curveAJ (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) :
    Nonempty (FieldAJ c π (FractionRing (Ab))
      (algebraMap (Ab) (FractionRing (Ab)))) := by
  set K := FractionRing (Ab)
  set κ : Ab →+* K := algebraMap _ _
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)
  obtain ⟨A⟩ := exists_curveAJ _ h1 h2 h3
  -- the transport of degree-zero classes
  let E : ∀ {L : Type u} [Field L] (φ : K →+* L),
      Multiplicative (picDegZero (baseFibreπ c π (φ.comp κ))) ≃*
        Multiplicative (picDegZero (extCurveπ (pullback.snd π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)) φ)) :=
    fun {L} _ φ => (picDegZeroEquiv (fibreExtIso c π κ φ : _ ≅ baseFibre c π (φ.comp κ))
      (baseFibreπ c π (φ.comp κ)) _ (fibreExtIso_hom_comp c π κ φ))
  refine ⟨{
    J := A.J
    aj := fun {L} _ φ hφ => (A.aj φ hφ).comp (E φ).toMonoidHom
    aj_injective := fun {L} _ φ hφ => (A.aj_injective φ hφ).comp (E φ).injective
    aj_surjective := ?_ }⟩
  intro L _ φ hφ ⟨σ, hσ⟩
  let e : extCurve (pullback.snd π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)) φ ≅
      baseFibre c π (φ.comp κ) := fibreExtIso c π κ φ
  have h' : e.hom ≫ baseFibreπ c π (φ.comp κ) =
      extCurveπ (pullback.snd π (Spec.map (CommRingCat.ofHom κ) ≫ c.ι)) φ :=
    fibreExtIso_hom_comp c π κ φ
  refine (A.aj_surjective φ hφ ⟨σ ≫ e.inv, ?_⟩).comp (E φ).surjective
  rw [Category.assoc, ← h', Iso.inv_hom_id_assoc]
  exact hσ

end Main

end KLOS.Neron.Spec.G

end
