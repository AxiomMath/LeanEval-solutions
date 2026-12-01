module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDecompV1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadMorphismAux1

set_option maxSynthPendingDepth 3

/-!
# (S3 core, limit step) Spreading a morphism out of `X ×_{k₁₀} Spec (L ⊗ S)`

`L/k₀` algebraic, `k₁₀ ⊆ L` a finite subextension, `S` a `k₀`-algebra.  For the finite
subextensions `K ⊇ k₁₀` of `L` put `T_K = K ⊗_{k₀} S`.  For `p : X ⟶ Spec k₁₀` quasi-compact and
quasi-separated, `X ×_{k₁₀} Spec (L ⊗ S)` is the limit of the `X ×_{k₁₀} Spec T_K`, so a morphism
to a scheme locally of finite presentation over `Spec S` comes from a finite stage (EGA IV 8.8.2).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S] (k₁₀ : IntermediateField k₀ L)

/-- the ring map `k₁₀ → K ⊗ S` for `K ≥ k₁₀`. -/
def rk (K : IntermediateField k₀ L) (h : k₁₀ ≤ K) : k₁₀ →+* K ⊗[k₀] S :=
  (algebraMap K (K ⊗[k₀] S)).comp (IntermediateField.inclusion h).toRingHom

/-- the ring map `k₁₀ → L ⊗ S`. -/
def rL : k₁₀ →+* L ⊗[k₀] S := (algebraMap L (L ⊗[k₀] S)).comp (algebraMap k₁₀ L)

/-- `K ↦ K ⊔ M`. -/
def supFun (M : IntermediateField k₀ L) [FiniteDimensional k₀ M] : FinSub k₀ L ⥤ FinSub k₀ L :=
  Monotone.functor (f := fun K => (⟨K.1 ⊔ M, by
    haveI := K.2
    exact IntermediateField.finiteDimensional_sup _ _⟩ : FinSub k₀ L))
    (fun K K' h => show K.1 ⊔ M ≤ K'.1 ⊔ M from sup_le_sup_right (show K.1 ≤ K'.1 from h) _)

theorem le_supFun (M : IntermediateField k₀ L) [FiniteDimensional k₀ M] (K : FinSub k₀ L) :
    M ≤ ((supFun k₀ L M).obj K).1 := le_sup_right

theorem le_supFun' (M : IntermediateField k₀ L) [FiniteDimensional k₀ M] (K : FinSub k₀ L) :
    K.1 ≤ ((supFun k₀ L M).obj K).1 := le_sup_left

variable (M : IntermediateField k₀ L) [FiniteDimensional k₀ M] (hM : k₁₀ ≤ M)


instance : (supFun k₀ L M).op.Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d => ⟨d, ⟨?_⟩⟩) (fun {d c} s s' => ?_)
  · exact (homOfLE (show d.unop ≤ (supFun k₀ L M).obj d.unop from
      (le_sup_left : d.unop.1 ≤ d.unop.1 ⊔ M))).op
  · exact ⟨c, 𝟙 c, by simp [Subsingleton.elim s s']⟩

open KLOS.Descent.V1 in
/-- the diagram `K ↦ Spec ((K ⊔ k₁₀) ⊗ S)`. -/
abbrev supDiagram : (FinSub k₀ L)ᵒᵖ ⥤ Scheme.{u} := (supFun k₀ L M).op ⋙ specDiagram k₀ S L

open KLOS.Descent.V1 in
/-- the cone with vertex `Spec (L ⊗ S)`. -/
def supCone : Cone (supDiagram k₀ L S M) :=
  Cone.whisker (supFun k₀ L M).op (specCone k₀ S L)

open KLOS.Descent.V1 in
/-- `supCone` is a limit cone when `L / k₀` is algebraic, obtained from `specConeIsLimit` by cofinal (initial) restriction along `supFun`. -/
def supConeIsLimit [Algebra.IsAlgebraic k₀ L] : IsLimit (supCone k₀ L S M) :=
  (Functor.Initial.isLimitWhiskerEquiv _ _).symm (specConeIsLimit k₀ S L)

open KLOS.Descent.V1 in
/-- `k₁₀ → K ⊗ S` as a morphism of commutative rings, for `K ≥ k₁₀`. -/
def rkc (K : FinSub k₀ L) (h : k₁₀ ≤ K.1) : CommRingCat.of k₁₀ ⟶ (tensorFun k₀ S L).obj K :=
  CommRingCat.ofHom (rk k₀ L S k₁₀ K.1 h)

open KLOS.Descent.V1 in
/-- `K ⊗ S → L ⊗ S`. -/
def tensK (K : FinSub k₀ L) : (tensorFun k₀ S L).obj K ⟶ CommRingCat.of (L ⊗[k₀] S) :=
  CommRingCat.ofHom (Algebra.TensorProduct.map (K.1.val : K.1 →ₐ[k₀] L) (AlgHom.id k₀ S)).toRingHom

open KLOS.Descent.V1 in
/-- the structure maps `Spec ((K ⊔ k₁₀) ⊗ S) ⟶ Spec k₁₀`. -/
def supBase : supDiagram k₀ L S M ⟶ (Functor.const (FinSub k₀ L)ᵒᵖ).obj (Spec (CommRingCat.of k₁₀)) where
  app i := Spec.map (rkc k₀ L S k₁₀ ((supFun k₀ L M).obj i.unop) (hM.trans (le_supFun k₀ L M _)))
  naturality {i j} f := by
    show Spec.map ((tensorFun k₀ S L).map ((supFun k₀ L M).map f.unop)) ≫
      Spec.map (rkc k₀ L S k₁₀ ((supFun k₀ L M).obj j.unop) (hM.trans (le_supFun k₀ L M _))) =
      Spec.map (rkc k₀ L S k₁₀ ((supFun k₀ L M).obj i.unop) (hM.trans (le_supFun k₀ L M _))) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1

open KLOS.Descent.V1 in
theorem supCone_comp (i : (FinSub k₀ L)ᵒᵖ) :
    (supCone k₀ L S M).π.app i ≫ (supBase k₀ L S k₁₀ M hM).app i =
      Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀)) := by
  show Spec.map ((tensorCocone k₀ S L).ι.app ((supFun k₀ L M).obj i.unop)) ≫
    Spec.map (rkc k₀ L S k₁₀ ((supFun k₀ L M).obj i.unop) (hM.trans (le_supFun k₀ L M _))) = _
  rw [← Spec.map_comp]
  congr 1

section Spread

variable {k₀ L S k₁₀}

open KLOS.Descent.V1 in
theorem tensor_leg_comp (K : FinSub k₀ L) (hle : k₁₀ ≤ K.1) :
    Spec.map (tensK k₀ L S K) ≫ Spec.map (rkc k₀ L S k₁₀ K hle) =
      Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀)) := by
  rw [← Spec.map_comp]
  congr 1

/-- the comparison `X ×_{k₁₀} Spec (L ⊗ S) ⟶ X ×_{k₁₀} Spec (K ⊗ S)`. -/
def spreadLeg {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k₁₀)) (K : FinSub k₀ L)
    (hle : k₁₀ ≤ K.1) :
    pullback p (Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀))) ⟶
      pullback p (Spec.map (rkc k₀ L S k₁₀ K hle)) :=
  pullback.lift (pullback.fst p _) (pullback.snd p _ ≫ Spec.map (tensK k₀ L S K))
    (by rw [Category.assoc, tensor_leg_comp]; exact pullback.condition)

@[reassoc (attr := simp)] theorem spreadLeg_fst {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k₁₀))
    (K : FinSub k₀ L) (hle : k₁₀ ≤ K.1) :
    spreadLeg (S := S) p K hle ≫ pullback.fst p _ = pullback.fst p _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem spreadLeg_snd {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k₁₀))
    (K : FinSub k₀ L) (hle : k₁₀ ≤ K.1) :
    spreadLeg (S := S) p K hle ≫ pullback.snd p _ = pullback.snd p _ ≫ Spec.map (tensK k₀ L S K) :=
  pullback.lift_snd _ _ _

include hM in
open KLOS.Descent.V1 in
theorem spread_lfp [Algebra.IsAlgebraic k₀ L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k₁₀))
    [QuasiCompact p] [QuasiSeparated p] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    [LocallyOfFinitePresentation f]
    (a : pullback p (Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀))) ⟶ Y)
    (ha : a ≫ f = pullback.snd p _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S →ₐ[k₀] L ⊗[k₀] S).toRingHom)) :
    ∃ (K : FinSub k₀ L) (hle : k₁₀ ≤ K.1) (_ : M ≤ K.1)
      (g : pullback p (Spec.map (rkc k₀ L S k₁₀ K hle)) ⟶ Y),
      spreadLeg p K hle ≫ g = a ∧
      g ≫ f = pullback.snd p _ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : S →ₐ[k₀] K.1 ⊗[k₀] S).toRingHom) := by
  let u := supBase k₀ L S k₁₀ M hM
  let c := supCone k₀ L S M
  let w := Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀))
  have hw : ∀ i, c.π.app i ≫ u.app i = w := supCone_comp k₀ L S k₁₀ M hM
  have hc := pbConeIsLimit (x := p) (E := supDiagram k₀ L S M) (u := u) c w hw
    (supConeIsLimit k₀ L S M)
  let t : pbDiagram p (supDiagram k₀ L S M) u ⟶ (Functor.const _).obj (Spec (CommRingCat.of S)) :=
    { app := fun i => pullback.snd p (u.app i) ≫
        (specDiagramToBase k₀ S L).app ((supFun k₀ L M).op.obj i)
      naturality := fun {i j} f' => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [pbDiagram_map_snd_assoc]
        congr 1
        simpa using (specDiagramToBase k₀ S L).naturality ((supFun k₀ L M).op.map f') }
  haveI : ∀ {i j : (FinSub k₀ L)ᵒᵖ} (f' : i ⟶ j), IsAffineHom ((supDiagram k₀ L S M).map f') :=
    fun {i j} f' => inferInstanceAs (IsAffineHom ((specDiagram k₀ S L).map ((supFun k₀ L M).op.map f')))
  haveI : ∀ i : (FinSub k₀ L)ᵒᵖ, IsAffineHom (u.app i) := fun i =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  haveI : ∀ i : (FinSub k₀ L)ᵒᵖ, IsAffineHom (pullback.fst p (u.app i)) := fun i =>
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback p _).flip
      inferInstance
  haveI : ∀ i : (FinSub k₀ L)ᵒᵖ, CompactSpace ((pbDiagram p (supDiagram k₀ L S M) u).obj i) :=
    fun i => by
      have : QuasiCompact (pullback.fst p (u.app i) ≫ p) := inferInstance
      exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst p (u.app i) ≫ p)
  haveI : ∀ i : (FinSub k₀ L)ᵒᵖ, QuasiSeparatedSpace ((pbDiagram p (supDiagram k₀ L S M) u).obj i) :=
    fun i => by
      have : QuasiSeparated (pullback.fst p (u.app i) ≫ p) := inferInstance
      exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst p (u.app i) ≫ p)
  obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (pbDiagram p (supDiagram k₀ L S M) u) t f (pbCone c w hw) hc a (by
      ext i
      show pbLeg c w hw i ≫ (pullback.snd p (u.app i) ≫
        (specDiagramToBase k₀ S L).app ((supFun k₀ L M).op.obj i)) = a ≫ f
      have hcone : c.π.app i ≫ (specDiagramToBase k₀ S L).app ((supFun k₀ L M).op.obj i) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
            S →ₐ[k₀] L ⊗[k₀] S).toRingHom) := by
        show Spec.map ((tensorCocone k₀ S L).ι.app ((supFun k₀ L M).obj i.unop)) ≫
          Spec.map (baseHom k₀ S L ((supFun k₀ L M).obj i.unop)) = _
        rw [← Spec.map_comp]
        congr 1
      have h1 : pbLeg c w hw i ≫ pullback.snd p (u.app i) = pullback.snd p w ≫ c.π.app i :=
        pbLeg_snd c w hw i
      rw [← Category.assoc]
      refine (congrArg (· ≫ (specDiagramToBase k₀ S L).app ((supFun k₀ L M).op.obj i)) h1).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (pullback.snd p w ≫ ·) hcone)).trans ha.symm)
  refine ⟨(supFun k₀ L M).obj i.unop, hM.trans (le_supFun k₀ L M _), le_supFun k₀ L M _, g, ?_, ?_⟩
  · exact hg1
  · exact hg2

end Spread

end KLOS.Descent

end
