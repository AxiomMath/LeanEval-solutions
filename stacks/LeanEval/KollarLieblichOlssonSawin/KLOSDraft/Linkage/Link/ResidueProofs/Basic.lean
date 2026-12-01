module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `Link/Residue.lean`: residue fields and `k`-algebra structures
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

namespace Res

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The structure map `k → κ(x)` is the ring map underlying `Spec κ(x) → X → Spec k`. -/
theorem specMap_residueAlg (x : X) :
    Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x) =
      X.fromSpecResidueField x ≫ f := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of k) (f x),
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  rw [Category.assoc, Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
  have h := Scheme.Γevaluation_naturality f x
  exact congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) h.symm

theorem finite_residueField_of_closed [LocallyOfFiniteType f] (x : X) (hx : IsClosed {x}) :
    letI := residueAlg f x
    Module.Finite k (X.residueField x) := by
  have hcl := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) := by
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← specMap_residueAlg, IsFinite.SpecMap_iff] at hfin
  exact hfin

instance (Z : Set X) : IsClosedImmersion (redSubι Z) :=
  inferInstanceAs (IsClosedImmersion (redIdeal Z).subschemeι)

theorem range_redSubι (Z : Set X) : Set.range (redSubι Z) = closure Z := by
  exact (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem range_redSubι_of_closed {Z : Set X} (hZ : IsClosed Z) : Set.range (redSubι Z) = Z := by
  rw [range_redSubι, hZ.closure_eq]

theorem range_ιT_of_closed {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) :
    Set.range (ιT Z W) = Z ∩ W := by
  refine (Scheme.Pullback.range_fst_comp (redSubι Z) (redSubι W)).trans ?_
  rw [range_redSubι_of_closed hZ, range_redSubι_of_closed hW]

section

variable {Y : Scheme.{u}} (g : Y ⟶ X) [IsPreimmersion g]

theorem residueFieldMap_bijective (y : Y) : Function.Bijective (g.residueFieldMap y) := by
  refine ⟨(g.residueFieldMap y).hom.injective, ?_⟩
  intro b
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨a, rfl⟩ := g.stalkMap_surjective y b
  exact ⟨IsLocalRing.residue _ a, IsLocalRing.ResidueField.map_residue _ _⟩

end

section

/-- `κ(g y) → κ(y)` is a map of `k`-algebras, where `κ(y)` has the structure through `g ≫ f`. -/
def residueMapAlgHom {Y : Scheme.{u}} (g : Y ⟶ X) (y : Y) :
    letI := residueAlg f (g y)
    letI := residueAlg (g ≫ f) y
    X.residueField (g y) →ₐ[k] Y.residueField y :=
  letI := residueAlg f (g y)
  letI := residueAlg (g ≫ f) y
  { (g.residueFieldMap y).hom with
    commutes' := fun r => by
      have h := Scheme.Γevaluation_naturality g y
      have h2 := congrArg (fun φ => ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ φ).hom r) h
      exact h2 }

/-- `κ(g y) ≃ₐ[k] κ(y)` for a preimmersion `g` (e.g. a closed immersion). -/
def residueAlgEquiv {Y : Scheme.{u}} (g : Y ⟶ X) [IsPreimmersion g] (y : Y) :
    letI := residueAlg f (g y)
    letI := residueAlg (g ≫ f) y
    X.residueField (g y) ≃ₐ[k] Y.residueField y :=
  letI := residueAlg f (g y)
  letI := residueAlg (g ≫ f) y
  AlgEquiv.ofBijective (residueMapAlgHom g y) (residueFieldMap_bijective g y)

/-- Evaluation `Γ(Y, ⊤) → κ(y)` is a map of `k`-algebras. -/
def gammaEvalAlgHom {Y : Scheme.{u}} (h : Y ⟶ Spec (.of k)) (y : Y) :
    letI := gammaAlg h
    letI := residueAlg h y
    Γ(Y, ⊤) →ₐ[k] Y.residueField y :=
  letI := gammaAlg h
  letI := residueAlg h y
  { (Y.Γevaluation y).hom with
    commutes' := fun r => rfl }

end

/-- A one-point integral scheme: evaluation `Γ(T, ⊤) → κ(t)` is bijective. -/
theorem gammaEvaluation_bijective (T : Scheme.{u}) [IsIntegral T] [Subsingleton T] (t : T) :
    Function.Bijective (T.Γevaluation t) := by
  have hF := isField_of_isIntegral_of_subsingleton T
  letI := hF.toField
  have hU := isAffineOpen_top T
  letI := T.presheaf.algebra_section_stalk (⟨t, trivial⟩ : (⊤ : T.Opens))
  haveI := hU.isLocalization_stalk (⟨t, trivial⟩ : (⊤ : T.Opens))
  refine ⟨(T.Γevaluation t).hom.injective, ?_⟩
  intro b
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj
    (hU.primeIdealOf (⟨t, trivial⟩ : (⊤ : T.Opens))).asIdeal.primeCompl s
  have hm : (m : Γ(T, ⊤)) ≠ 0 := fun h0 => m.2 (by rw [h0]; exact Ideal.zero_mem _)
  have hs : algebraMap Γ(T, ⊤) (T.presheaf.stalk t) (a * (m : Γ(T, ⊤))⁻¹) = s := by
    have h1 : algebraMap Γ(T, ⊤) (T.presheaf.stalk t) ((m : Γ(T, ⊤)) * (m : Γ(T, ⊤))⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hm, map_one]
    simp only [Subtype.coe_mk] at h
    rw [map_mul, ← h, mul_assoc, ← map_mul, h1, mul_one]
  exact ⟨a * (m : Γ(T, ⊤))⁻¹, by rw [← hs]; rfl⟩

instance (Z W : Set X) : IsClosedImmersion (ιT Z W) := by
  unfold ιT interSch
  infer_instance

theorem gamma_inter_equiv_residue_aux (Z W : Set X) (p : X)
    (hZ : IsClosed Z) (hW : IsClosed W)
    (hZW : Z ∩ W = {p}) (hred : IsReduced (interSch Z W)) :
    letI := gammaAlg (ιT Z W ≫ f)
    letI := residueAlg f p
    Nonempty (Γ(interSch Z W, ⊤) ≃ₐ[k] X.residueField p) := by
  have hr : Set.range (ιT Z W) = {p} := by rw [range_ιT_of_closed hZ hW, hZW]
  obtain ⟨t, rfl⟩ : p ∈ Set.range (ιT Z W) := by rw [hr]; rfl
  haveI : Subsingleton (interSch Z W) := ⟨fun a b => by
    apply (ιT Z W).isEmbedding.injective
    have ha : ιT Z W a ∈ Set.range (ιT Z W) := ⟨a, rfl⟩
    have hb : ιT Z W b ∈ Set.range (ιT Z W) := ⟨b, rfl⟩
    rw [hr] at ha hb
    exact ha.trans hb.symm⟩
  haveI : Nonempty (interSch Z W) := ⟨t⟩
  haveI : IsIntegral (interSch Z W) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨⟨inferInstance⟩, hred⟩
  letI := gammaAlg (ιT Z W ≫ f)
  letI := residueAlg f (ιT Z W t)
  letI := residueAlg (ιT Z W ≫ f) t
  exact ⟨(AlgEquiv.ofBijective (gammaEvalAlgHom (ιT Z W ≫ f) t)
    (gammaEvaluation_bijective _ t)).trans (residueAlgEquiv (f := f) (ιT Z W) t).symm⟩

theorem exists_pt_bijective (Z W : Set X) (p : X)
    (hZ : IsClosed Z) (hW : IsClosed W)
    (hZW : Z ∩ W = {p}) (hred : IsReduced (interSch Z W)) :
    ∃ t : interSch Z W, ιT Z W t = p ∧ Function.Bijective ((interSch Z W).Γevaluation t) := by
  have hr : Set.range (ιT Z W) = {p} := by rw [range_ιT_of_closed hZ hW, hZW]
  obtain ⟨t, ht⟩ : p ∈ Set.range (ιT Z W) := by rw [hr]; rfl
  haveI : Subsingleton (interSch Z W) := ⟨fun a b => by
    apply (ιT Z W).isEmbedding.injective
    have ha : ιT Z W a ∈ Set.range (ιT Z W) := ⟨a, rfl⟩
    have hb : ιT Z W b ∈ Set.range (ιT Z W) := ⟨b, rfl⟩
    rw [hr] at ha hb
    exact ha.trans hb.symm⟩
  haveI : Nonempty (interSch Z W) := ⟨t⟩
  haveI : IsIntegral (interSch Z W) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨⟨inferInstance⟩, hred⟩
  exact ⟨t, ht, gammaEvaluation_bijective _ t⟩

end Res

end Link

end KLOS

end
