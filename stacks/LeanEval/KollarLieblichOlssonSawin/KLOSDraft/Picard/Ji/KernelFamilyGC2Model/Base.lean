module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphBase0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Connected
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Surj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Factor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Dense
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Iso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Branch
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Birational
public import StacksFrontier.Topology.Dimension.ClosedSubsetDimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CutStalkDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2GraphEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Ratio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Closed

set_option maxSynthPendingDepth 3

/-!
# Model of the generic fibre: base definitions

Part of the split of `KernelFamilyGC2Model`: `genK`, the model `Z(t)`, `StalkCoord`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji.GC

section GenK

variable (k : Type u) [Field k] (m : ℕ)

/-- The residue field of `ℙᵐ_k` at its generic point (the function field `k(ℙᵐ)`). -/
abbrev genK : Type u :=
  (projectiveSpaceOver m (Spec (.of k))).residueField
    (genericPoint (projectiveSpaceOver m (Spec (.of k))))

/-- The structure ring map `k → k(ℙᵐ)`. -/
def genKHom : k →+* genK k m :=
  (Spec.preimage ((projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
    (genericPoint (projectiveSpaceOver m (Spec (.of k)))) ≫
      projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k))).hom

instance genKAlgebra : Algebra k (genK k m) := (genKHom k m).toAlgebra

theorem specMap_algebraMap_genK :
    Spec.map (CommRingCat.ofHom (algebraMap k (genK k m))) =
      (projectiveSpaceOver m (Spec (.of k))).fromSpecResidueField
        (genericPoint (projectiveSpaceOver m (Spec (.of k)))) ≫
        projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) :=
  Spec.map_preimage _

end GenK

section CharZero

/-- The residue field at the generic point of `ℙᵐ_k` has characteristic `0` when `k` does
(it is a `k`-algebra). -/
instance charZero_residueField_projectiveSpace {k : Type u} [Field k] [CharZero k] (m : ℕ) :
    CharZero ((projectiveSpaceOver m (Spec (.of k))).residueField
      (genericPoint (projectiveSpaceOver m (Spec (.of k))))) := by
  let Y := projectiveSpaceOver m (Spec (.of k))
  let g : Y ⟶ Spec (.of k) := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)
  let φ : k →+* Y.residueField (genericPoint Y) :=
    (Y.residue (genericPoint Y)).hom.comp
      ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom)
  exact charZero_of_injective_ringHom φ.injective

end CharZero

section Model

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))} {m : ℕ}

/-- The morphism `F = X'_η ⟶ X_K` induced by `(p ∘ fiberι, c)`. -/
def genFibreToBC {X' : Scheme.{u}} (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f) :
    q.fiber (genericPoint _) ⟶ Bertini.baseChange f (genK k m) :=
  pullback.lift (q.fiberι (genericPoint _) ≫ p) (q.fiberToSpecResidueField (genericPoint _)) (by
    rw [Category.assoc, ← hq, Scheme.Hom.fiber_fac_assoc,
      specMap_algebraMap_genK])

/-- The sections `sᵢ = τᵢ₊₁ − tᵢ τ₀` of `L_K` on `X_K` (`i = 1..m`). -/
def ratioSec (τ : Fin (m + 1) → V) (t : Fin m → genK k m) (i : Fin m) :
    Γ(Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)), ⊤) :=
  show Γ(Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)), ⊤) from
    (Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
        (τ i.succ : Stacks.Bertini.globalSections k f _) -
      t i • Lefschetz.bcSec f (genK k m) (tensorPowModule X L₀ (d : ℤ))
        (τ 0 : Stacks.Bertini.globalSections k f _) :
      Stacks.Bertini.globalSections (genK k m) (Lefschetz.bcStruct f (genK k m)) _)

/-- The ideal sheaf of `Z = Z(s₁, …, s_m) ⊆ X_K`. -/
def modelIdeal (τ : Fin (m + 1) → V) (t : Fin m → genK k m) :
    (Bertini.baseChange f (genK k m)).IdealSheafData :=
  cut ⊥ (fun _ : Fin m => Lefschetz.bcModule f (genK k m) (tensorPowModule X L₀ (d : ℤ)))
    (ratioSec τ t)

/-- The scheme `Z = Z(τᵢ − tᵢ τ₀ : i = 1..m) ⊆ X_K`. -/
abbrev modelZ (τ : Fin (m + 1) → V) (t : Fin m → genK k m) : Scheme.{u} :=
  (modelIdeal τ t).subscheme

/-- The base locus `B_K ∩ Z`. -/
def modelBase (τ : Fin (m + 1) → V) (t : Fin m → genK k m) : Set (modelZ τ t) :=
  (fun z => (modelIdeal τ t).subschemeι z) ⁻¹' (Lefschetz.bcProj f (genK k m) ⁻¹'
    baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)))

theorem isClosed_modelBase (τ : Fin (m + 1) → V) (t : Fin m → genK k m) :
    IsClosed (modelBase τ t) :=
  ((isClosed_baseLocus _).preimage (Lefschetz.bcProj f (genK k m)).continuous).preimage
    (modelIdeal τ t).subschemeι.continuous

/-- The structure morphism `Z(t) ⟶ Spec K`. -/
abbrev modelHom (τ : Fin (m + 1) → V) (t : Fin m → genK k m) : modelZ τ t ⟶ Spec (.of (genK k m)) :=
  (modelIdeal τ t).subschemeι ≫ Lefschetz.bcStruct f (genK k m)

/-- In a Jacobson space, a point of a finite closed set is a closed point. -/
theorem isClosed_singleton_of_mem_finite_closed {Z : Type*} [TopologicalSpace Z] [JacobsonSpace Z]
    {B : Set Z} (hBc : IsClosed B) (hB : B.Finite) {z : Z} (hz : z ∈ B) : IsClosed ({z} : Set Z) := by
  have hsub : closure ({z} : Set Z) ∩ closedPoints Z ⊆ B := fun x hx =>
    closure_minimal (Set.singleton_subset_iff.mpr hz) hBc hx.1
  have hfc : IsClosed (closure ({z} : Set Z) ∩ closedPoints Z) := by
    have : closure ({z} : Set Z) ∩ closedPoints Z =
        ⋃ x ∈ closure ({z} : Set Z) ∩ closedPoints Z, ({x} : Set Z) :=
      (Set.biUnion_of_singleton _).symm
    rw [this]
    exact (hB.subset hsub).isClosed_biUnion fun x hx => hx.2
  have h := JacobsonSpace.closure_inter_closedPoints
    (isClosed_closure : IsClosed (closure ({z} : Set Z)))
  rw [hfc.closure_eq] at h
  have hb' : z ∈ closure ({z} : Set Z) ∩ closedPoints Z := by
    rw [h]; exact subset_closure rfl
  exact hb'.2

section StalkCoord

open TopologicalSpace Opposite

/-- **A stalk coordinate for an invertible module.**  For an invertible module `M` on a scheme `Y`
and a point `z`, there is an additive, `Γ(Y,⊤)`-semilinear map `φ : Γ(M, ⊤) → 𝒪_{Y,z}` ("coordinate
in a local frame") such that the stalk of the zero scheme of a section `s` is `(φ s)`. -/
theorem exists_stalkCoord {Y : Scheme.{u}} (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1] (z : Y) :
    ∃ φ : Γ(M, ⊤) →+ Y.presheaf.stalk z,
      (∀ (r : Γ(Y, ⊤)) (s : Γ(M, ⊤)), φ (r • s) = Y.presheaf.germ ⊤ z trivial r * φ s) ∧
      ∀ s : Γ(M, ⊤), IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection Y M s) z =
        Ideal.span {φ s} := by
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M 1
  obtain ⟨U, hU, hxU, -, ⟨e⟩⟩ := Stacks.Chow.SectionZeroScheme.exists_frame M 1 (W := ⊤) (x := z) trivial
  have hxU' : z ∈ U.ι ''ᵁ ⊤ := by rwa [Scheme.Opens.ι_image_top]
  let c := Stacks.Chow.SectionZeroScheme.frameCoord M U e ⟨0⟩
  refine ⟨
    { toFun := fun s => Y.presheaf.germ (U.ι ''ᵁ ⊤) z hxU' (c (M.presheaf.map (homOfLE le_top).op s))
      map_zero' := by simp
      map_add' := fun a b => by simp }, ?_, ?_⟩
  · intro r s
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h1 : M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op (r • s) =
        (Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op r) •
          M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op s :=
      PresheafOfModules.map_smul _ _ _ _
    rw [h1, map_smul, smul_eq_mul, map_mul, Y.presheaf.germ_res_apply]
  · intro s
    rw [IdealSheafData.stalk_eq_map_germ _ z ⟨U.ι ''ᵁ ⊤, Stacks.Chow.SectionZeroScheme.isAffineOpen_image_top hU⟩ hxU',
      Stacks.Chow.SectionZeroScheme.zeroSchemeOfSection_ideal_frame M U e s _, Ideal.map_span]
    congr 1
    ext y
    simp [c, Set.mem_range, Set.mem_image, Unique.exists_iff, eq_comm]
    exact Iff.rfl


end StalkCoord

end Model

end KLOS.Ji.GC

end
