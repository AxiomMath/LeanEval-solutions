module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Family

set_option maxSynthPendingDepth 3

/-!
# The universal family of a net (leaf N6b-F, proved)

For a rank-3 linear system `V` with basis `e` on a proper `k`-scheme `X` (`k = k̄`), the
universal divisor `H_univ = Z(Σ xᵢ eᵢ) ⊆ 𝔸³_X` of `Stacks.Bertini.FamilyDivisors` gives a morphism
`H_univ → 𝔸³_k ≅ Spec k[x₀,x₁,x₂]` of finite presentation whose fibre over the `k`-point `w`
is geometrically irreducible iff `Z(Σ wᵢ eᵢ)` is irreducible.
-/

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits Topology KLOS.Bertini
universe u
@[expose] public noncomputable section
namespace KLOS.Bertini.Jouanolou.PencilProofs
variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {L : X.Modules} [IsInvertibleModule X L]

theorem finrank_eq_three (V : LinSys f L) (e : Module.Basis (Fin 3) k V) : Module.finrank k V = 3 := by
  simpa using Module.finrank_eq_card_basis e

def famOf (V : LinSys f L) (e : Module.Basis (Fin 3) k V) : Stacks.Bertini.FamilyDivisors.{u,u} where
  k := k
  V := V
  X := X
  toBase := f
  L := L
  isInvertible := (‹Stacks.Ample.IsInvertibleModule X L› : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
  ψ := V.subtype
  isFiniteDimensional := Module.Finite.of_basis e
  basis := e.reindex (finCongr (finrank_eq_three V e).symm)

theorem famOf_fp (V : LinSys f L) (e : Module.Basis (Fin 3) k V) [IsProper f] :
    FinitePresentation (famOf V e).universalFamily := by
  haveI : LocallyOfFiniteType (famOf V e).toBase := inferInstanceAs (LocallyOfFiniteType f)
  haveI : QuasiCompact (famOf V e).toBase := inferInstanceAs (QuasiCompact f)
  have h1 : LocallyOfFiniteType (famOf V e).universalFamily :=
    Stacks.Bertini.FamilyDivisors.locallyOfFiniteType_universalFamily (famOf V e)
  have h2 : QuasiCompact (famOf V e).universalFamily :=
    Stacks.Bertini.FamilyDivisors.quasiCompact_universalFamily (famOf V e)
  haveI : IsLocallyNoetherian (famOf V e).parameterBase :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸((famOf V e).basisIndex; Spec (.of (famOf V e).k)) ↘ Spec (.of (famOf V e).k))
  have h3 : LocallyOfFinitePresentation (famOf V e).universalFamily := inferInstance
  have h4 : QuasiSeparated (famOf V e).universalFamily := by
    haveI := Stacks.Bertini.FamilyDivisors.noetherianSpace_universalDivisorScheme (famOf V e)
    infer_instance
  exact ⟨h3, h2, h4⟩

section Fibre
open Stacks.Bertini

variable (D : FamilyDivisors.{u,u})

theorem snd_eq_fst_comp : pullback.snd D.toBase (Spec.map (CommRingCat.ofHom (algebraMap D.k D.k))) =
    D.baseChangeToX D.k ≫ D.toBase := by
  have h := pullback.condition (f := D.toBase) (g := Spec.map (CommRingCat.ofHom (algebraMap D.k D.k)))
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap D.k D.k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact (Category.comp_id _).symm.trans
    ((congrArg (fun m => pullback.snd D.toBase (Spec.map (CommRingCat.ofHom (algebraMap D.k D.k))) ≫ m)
      h2.symm).trans h.symm)

theorem baseChangeScalar_self (a : D.k) :
    D.baseChangeScalar D.k a = (D.baseChangeToX D.k).appTop (Stacks.Bertini.baseRingHom D.k D.toBase a) := by
  unfold FamilyDivisors.baseChangeScalar
  rw [snd_eq_fst_comp D]
  rfl

/-- The constant `c ∈ k` as a global function on `X`. -/
def kc (D : FamilyDivisors.{u,u}) (c : D.k) : Γ(D.X, ⊤) :=
  D.toBase.appTop ((Scheme.ΓSpecIso (.of D.k)).inv c)

/-- A `k`-linear global section as a global section. -/
def secG (D : FamilyDivisors.{u,u}) (x : globalSections D.k D.toBase D.L) : Γ(D.L, ⊤) := x

theorem secG_sum {ι : Type*} (t : Finset ι) (x : ι → globalSections D.k D.toBase D.L) :
    secG D (∑ i ∈ t, x i) = ∑ i ∈ t, secG D (x i) := rfl

theorem secG_smul (c : D.k) (x : globalSections D.k D.toBase D.L) :
    secG D (c • x) = kc D c • secG D x := rfl

theorem specializedSection_eq (a : Fin (Module.finrank D.k D.V) → D.k) :
    D.specializedSection D.k a = pullbackGlobalSections (D.baseChangeToX D.k) D.L
      (secG D (∑ i, a i • D.ψ (D.basis i))) := by
  unfold FamilyDivisors.specializedSection
  rw [secG_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [baseChangeScalar_self, secG_smul, ← show kc D (a i) = Stacks.Bertini.baseRingHom D.k D.toBase (a i) from rfl, SectionsEqualizer.pullbackGlobalSections_smul]
  rfl

theorem support_specializedDivisor (a : Fin (Module.finrank D.k D.V) → D.k) :
    ((D.specializedDivisor D.k a).support : Set (D.baseChange D.k)) =
      (D.baseChangeToX D.k) ⁻¹' KLOS.Bertini.zeroLocus D.L (secG D (∑ i, a i • D.ψ (D.basis i))) := by
  unfold FamilyDivisors.specializedDivisor
  rw [specializedSection_eq]
  have h := Stacks.Divisors.zeroScheme_pullback (D.baseChangeToX D.k) D.L (secG D (∑ i, a i • D.ψ (D.basis i)))
  have h2 : zeroScheme (D.baseChange D.k) ((Scheme.Modules.pullback (D.baseChangeToX D.k)).obj D.L)
      (pullbackGlobalSections (D.baseChangeToX D.k) D.L (secG D (∑ i, a i • D.ψ (D.basis i)))) =
      (zeroSchemeOfSection D.X D.L (secG D (∑ i, a i • D.ψ (D.basis i)))).comap (D.baseChangeToX D.k) := h
  rw [h2, Scheme.IdealSheafData.support_comap]
  rfl

theorem irr_iff_range {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) (hf : IsEmbedding f) :
    IrreducibleSpace α ↔ IsIrreducible (Set.range f) := by
  constructor
  · intro h
    have := (IrreducibleSpace.isIrreducible_univ α).image f hf.continuous.continuousOn
    simpa using this
  · intro h
    haveI : IrreducibleSpace (Set.range f) := Subtype.irreducibleSpace h
    exact (hf.toHomeomorph.irreducibleSpace_iff).mpr this

theorem irr_preimage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (e : α ≃ₜ β) (s : Set β) :
    IsIrreducible (e ⁻¹' s) ↔ IsIrreducible s := by
  constructor
  · intro h
    have := h.image e e.continuous.continuousOn
    rwa [Set.image_preimage_eq _ e.surjective] at this
  · intro h
    have := h.image e.symm e.symm.continuous.continuousOn
    rwa [Homeomorph.image_symm] at this

instance isIso_baseChangeToX : IsIso (D.baseChangeToX D.k) := by
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap D.k D.k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap D.k D.k))) := by rw [h2]; infer_instance
  exact (inferInstance : IsIso (pullback.fst D.toBase (Spec.map (CommRingCat.ofHom (algebraMap D.k D.k)))))

theorem gi_iff_irreducibleSpace [IsAlgClosed D.k] {H : Scheme.{u}} (π : H ⟶ Spec (.of D.k))
    (q : Spec (.of D.k)) :
    GeometricallyIrreducible (π.fiberToSpecResidueField q) ↔ IrreducibleSpace H := by
  have hsub : Subsingleton (Spec (.of D.k)) := inferInstance
  have h1 : GeometricallyIrreducible π ↔ GeometricallyIrreducible (π.fiberToSpecResidueField q) := by
    rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
    exact ⟨fun h => h q, fun h s => by rwa [Subsingleton.elim s q]⟩
  rw [← h1]
  constructor
  · intro h
    exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton π
  · intro h
    exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed D.k H π

theorem fiber_gi_iff [IsAlgClosed D.k] (a : Fin (Module.finrank D.k D.V) → D.k) (q : Spec (.of D.k)) :
    GeometricallyIrreducible (D.universalFamily.fiberToSpecResidueField (D.parameterPoint a q)) ↔
      IsIrreducible (KLOS.Bertini.zeroLocus D.L (secG D (∑ i, a i • D.ψ (D.basis i)))) := by
  obtain ⟨φ, hφ⟩ := D.exists_isPullback_universalFamily D.k a
  have hset := geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback D.universalFamily _ φ
    (D.parameterPoint a) hφ
  have h1 : GeometricallyIrreducible
      ((((D.specializedDivisor D.k a).subschemeι ≫ D.baseChangeToSpec D.k)).fiberToSpecResidueField q) ↔
      GeometricallyIrreducible (D.universalFamily.fiberToSpecResidueField (D.parameterPoint a q)) := by
    have := congrArg (q ∈ ·) hset
    simpa using this
  rw [← h1, gi_iff_irreducibleSpace D, irr_iff_range _ (D.specializedDivisor D.k a).subschemeι.isEmbedding,
    Scheme.IdealSheafData.range_subschemeι, support_specializedDivisor]
  exact irr_preimage (Scheme.homeoOfIso (asIso (D.baseChangeToX D.k))) _

/-- The evaluation `k[x_i] → k` at the point `a`. -/
def evalAt (a : Fin (Module.finrank D.k D.V) → D.k) : MvPolynomial D.basisIndex D.k →+* D.k :=
  (MvPolynomial.aeval (fun i : D.basisIndex => a i.down)).toRingHom

theorem parameterPoint_eq (a : Fin (Module.finrank D.k D.V) → D.k) :
    D.parameterPoint a = Spec.map (CommRingCat.ofHom (evalAt D a)) ≫
      (AffineSpace.SpecIso D.basisIndex (.of D.k)).inv := by
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, D.parameterPoint_comp_base D.k a]
    congr 1
    ext x
    simp [evalAt]
  · rw [Scheme.Hom.comp_appTop]
    rw [D.parameterPoint_appTop_coord D.k a i, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    simp [evalAt]

/-- The reindexing equivalence `Fin 3 ≃ basisIndex`. -/
def reidx (V : LinSys f L) (e : Module.Basis (Fin 3) k V) : Fin 3 ≃ (famOf V e).basisIndex :=
  (finCongr (finrank_eq_three V e).symm).trans Equiv.ulift.symm

/-- The renaming ring isomorphism `k[x₀,x₁,x₂] ≃ k[basisIndex]`. -/
def renameRingEquiv (V : LinSys f L) (e : Module.Basis (Fin 3) k V) :
    MvPolynomial (Fin 3) k ≃+* MvPolynomial (famOf V e).basisIndex k :=
  (MvPolynomial.renameEquiv k (reidx V e)).toRingEquiv

instance isIso_specMap_rename (V : LinSys f L) (e : Module.Basis (Fin 3) k V) :
    IsIso (Spec.map (CommRingCat.ofHom (renameRingEquiv V e).toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (renameRingEquiv V e).toCommRingCatIso.hom))

/-- The identification `𝔸^r_k ≅ Spec k[x₀,x₁,x₂]`. -/
def paramIso (V : LinSys f L) (e : Module.Basis (Fin 3) k V) :
    (famOf V e).parameterBase ≅ Spec (.of (MvPolynomial (Fin 3) k)) :=
  AffineSpace.SpecIso (famOf V e).basisIndex (.of k) ≪≫
    asIso (Spec.map (CommRingCat.ofHom (renameRingEquiv V e).toRingHom))

/-- The coordinates of the `k`-point `w` of `𝔸³` in the basis index of `famOf V e`. -/
def coordOf (V : LinSys f L) (e : Module.Basis (Fin 3) k V) (w : Fin 3 → k) :
    Fin (Module.finrank (famOf V e).k (famOf V e).V) → (famOf V e).k :=
  fun i => w ((reidx V e).symm (ULift.up i))

theorem paramIso_point_comp (V : LinSys f L) (e : Module.Basis (Fin 3) k V) (w : Fin 3 → k) :
    (famOf V e).parameterPoint (coordOf V e w) ≫ (paramIso V e).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) := by
  rw [parameterPoint_eq]
  change Spec.map (CommRingCat.ofHom (evalAt (famOf V e) (coordOf V e w))) ≫
      (AffineSpace.SpecIso (famOf V e).basisIndex (CommRingCat.of k)).inv ≫
        ((AffineSpace.SpecIso (famOf V e).basisIndex (CommRingCat.of k)).hom ≫
          Spec.map (CommRingCat.ofHom (renameRingEquiv V e).toRingHom)) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom)
  erw [Iso.inv_hom_id_assoc, ← Spec.map_comp]
  congr 1
  ext p
  · change (MvPolynomial.eval (fun i => coordOf V e w i.down))
      (MvPolynomial.renameEquiv k (reidx V e) (MvPolynomial.C p)) = MvPolynomial.eval w (MvPolynomial.C p)
    simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact (MvPolynomial.eval_C p).trans (MvPolynomial.eval_C p).symm
  · change (MvPolynomial.eval (fun i : (famOf V e).basisIndex => coordOf V e w i.down))
      (MvPolynomial.renameEquiv k (reidx V e) (MvPolynomial.X p)) = MvPolynomial.eval w (MvPolynomial.X p)
    simp only [coordOf, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    refine ((MvPolynomial.eval_X _).trans ?_).trans (MvPolynomial.eval_X p).symm
    simp only [reidx]
    exact congrArg w (Equiv.symm_apply_apply _ p)

theorem secG_coord (V : LinSys f L) (e : Module.Basis (Fin 3) k V) (w : Fin 3 → k) :
    secG (famOf V e) (∑ i, coordOf V e w i • (famOf V e).ψ ((famOf V e).basis i)) =
      sec (∑ j, w j • e j) := by
  let c : Fin (Module.finrank k V) ≃ Fin 3 := (finCongr (finrank_eq_three V e).symm).symm
  have h1 : ∀ i : Fin (Module.finrank k V), coordOf V e w i • (famOf V e).ψ ((famOf V e).basis i) =
      w (c i) • (e (c i) : Stacks.Bertini.globalSections k f L) := by
    intro i
    have hb : (famOf V e).basis i = e (c i) := by
      show (e.reindex (finCongr (finrank_eq_three V e).symm)) i = e (c i)
      rw [Module.Basis.reindex_apply]
    have hc : coordOf V e w i = w (c i) := by
      simp only [coordOf, reidx, c]
      rfl
    rw [hb, hc]
    rfl
  refine (congrArg (secG (famOf V e)) (Finset.sum_congr rfl (fun i _ => h1 i))).trans ?_
  change (∑ i, w (c i) • (e (c i) : Stacks.Bertini.globalSections k f L)) = ((∑ j, w j • e j : V) : Stacks.Bertini.globalSections k f L)
  rw [Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  exact Equiv.sum_comp c (fun j => w j • (e j : Stacks.Bertini.globalSections k f L))

end Fibre
/-- **N6b-F.** The universal family `Z(Σ xᵢ eᵢ) ⊆ 𝔸³_X → 𝔸³_k` of the net is of finite
presentation, and over a `k`-point `w` its fibre is geometrically irreducible iff the member
`Z(Σ wᵢ eᵢ)` is irreducible. -/
theorem exists_family [IsAlgClosed k] [IsProper f] (V : LinSys f L)
    (e : Module.Basis (Fin 3) k V) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ Spec (.of (MvPolynomial (Fin 3) k))), FinitePresentation p ∧
      ∀ w : Fin 3 → k, GeometricallyIrreducible (p.fiberToSpecResidueField (pt w)) ↔
        IsIrreducible (locus (∑ i, w i • e i)) := by
  refine ⟨(famOf V e).universalDivisorScheme, (famOf V e).universalFamily ≫ (paramIso V e).hom, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := famOf_fp V e
    haveI := h1
    haveI := h2
    haveI := h3
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · intro w
    set q0 : Spec (.of k) := genericPoint (Spec (.of k)) with hq0
    have hpt : pt w = (paramIso V e).hom ((famOf V e).parameterPoint (coordOf V e w) q0) := by
      have := congrArg (fun m : Spec (.of k) ⟶ Spec (.of (MvPolynomial (Fin 3) k)) => m q0)
        (paramIso_point_comp V e w)
      exact this.symm
    rw [hpt, prop_fiberToSpecResidueField_comp_iso_iff (P := @GeometricallyIrreducible)
      (famOf V e).universalFamily (paramIso V e)]
    haveI : IsAlgClosed (famOf V e).k := inferInstanceAs (IsAlgClosed k)
    refine (fiber_gi_iff (famOf V e) (coordOf V e w) q0).trans ?_
    rw [secG_coord]
    rfl
end KLOS.Bertini.Jouanolou.PencilProofs
end
