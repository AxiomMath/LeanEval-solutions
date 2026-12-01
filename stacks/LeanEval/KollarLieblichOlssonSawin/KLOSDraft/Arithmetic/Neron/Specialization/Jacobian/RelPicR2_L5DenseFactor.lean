module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A scheme map hitting only the generic point factors through its residue field

If `S` is integral, `V ⊆ S` an affine open, and `v : T ⟶ S` has range in `D(g)` for every nonzero
`g ∈ Γ(S, V)`, then `v` factors through `Spec κ(ξ) ⟶ S` (`ξ` the generic point).  Used for the
limit property of the generic fibre (`RelPicR2_L5DenseCone`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Neron.Spec.R2.Dense

theorem isUnit_of_basicOpen_eq_top_aux (T : Scheme.{u}) (s : Γ(T, ⊤)) (h : T.basicOpen s = ⊤) : IsUnit s := by
  have := RingedSpace.isUnit_res_basicOpen T.toRingedSpace s
  generalize_proofs p at this
  revert this p
  have h : T.toRingedSpace.basicOpen s = ⊤ := h
  generalize T.toRingedSpace.basicOpen s = U at h ⊢
  subst h
  intro p this
  have e : homOfLE p = 𝟙 _ := Subsingleton.elim _ _
  rw [e] at this
  simpa using this

theorem exists_lift_residueField {S : Scheme.{u}} [IsIntegral S] {V : S.Opens} (hV : IsAffineOpen V)
    [Nonempty V] {T : Scheme.{u}} (v : T ⟶ S)
    (hv : ∀ g : Γ(S, V), g ≠ 0 → Set.range v ⊆ S.basicOpen g) :
    ∃ w : T ⟶ Spec (S.residueField (genericPoint S)),
      w ≫ S.fromSpecResidueField (genericPoint S) = v := by
  have hVmem : Set.range v ⊆ V := fun x hx => S.basicOpen_le (1 : Γ(S, V)) (hv 1 one_ne_zero hx)
  have hξ : genericPoint S ∈ V :=
    ((genericPoint_spec S).mem_open_set_iff V.isOpen).mpr (by simpa using (Set.nonempty_coe_sort.mp ‹Nonempty V›))
  let v₀ : T ⟶ V := IsOpenImmersion.lift V.ι v (by simpa using hVmem)
  let v₁ : T ⟶ Spec Γ(S, V) := v₀ ≫ hV.isoSpec.hom
  have hv₁ : v₁ ≫ hV.fromSpec = v := by
    rw [Category.assoc, hV.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
  let φ : Γ(S, V) ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso Γ(S, V)).inv ≫ v₁.appTop
  have hφ : ∀ g : Γ(S, V), g ≠ 0 → IsUnit (φ g) := by
    intro g hg
    apply isUnit_of_basicOpen_eq_top_aux
    show T.basicOpen (v₁.app ⊤ ((Scheme.ΓSpecIso Γ(S, V)).inv g)) = ⊤
    rw [← Scheme.preimage_basicOpen, ← hV.fromSpec_preimage_basicOpen', ← Scheme.Hom.comp_preimage,
      hv₁]
    refine top_unique ?_
    intro x _
    exact hv g hg ⟨x, rfl⟩
  haveI := hV.isLocalization_stalk ⟨genericPoint S, hξ⟩
  have hg : ∀ y : (hV.primeIdealOf ⟨genericPoint S, hξ⟩).asIdeal.primeCompl, IsUnit (φ.hom y.1) := by
    intro y
    refine hφ y.1 ?_
    intro h0
    apply y.2
    rw [h0]
    exact Submodule.zero_mem _
  let ψ := IsLocalization.lift (M := (hV.primeIdealOf ⟨genericPoint S, hξ⟩).asIdeal.primeCompl)
    (S := S.presheaf.stalk (genericPoint S)) hg
  have hψ : ψ.comp (algebraMap Γ(S, V) (S.presheaf.stalk (genericPoint S))) = φ.hom :=
    IsLocalization.lift_comp (M := (hV.primeIdealOf ⟨genericPoint S, hξ⟩).asIdeal.primeCompl) hg
  have hgerm : (algebraMap Γ(S, V) (S.presheaf.stalk (genericPoint S)))
      = (S.presheaf.germ V (genericPoint S) hξ).hom := rfl
  let w₁ : T ⟶ Spec (S.presheaf.stalk (genericPoint S)) :=
    ΓSpec.adjunction.homEquiv T (Opposite.op (S.presheaf.stalk (genericPoint S)))
      (CommRingCat.ofHom ψ).op
  have hw₁ : w₁ ≫ Spec.map (S.presheaf.germ V (genericPoint S) hξ) = v₁ := by
    apply ext_to_Spec
    have key1 : (Scheme.ΓSpecIso (S.presheaf.stalk (genericPoint S))).inv ≫ w₁.appTop =
        CommRingCat.ofHom ψ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom ψ)
    have nat := Scheme.ΓSpecIso_naturality (S.presheaf.germ V (genericPoint S) hξ)
    have key2 : (Scheme.ΓSpecIso Γ(S, V)).inv ≫
        (Spec.map (S.presheaf.germ V (genericPoint S) hξ)).appTop =
        S.presheaf.germ V (genericPoint S) hξ ≫ (Scheme.ΓSpecIso (S.presheaf.stalk (genericPoint S))).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact nat
    show (Scheme.ΓSpecIso Γ(S, V)).inv ≫ ((Spec.map (S.presheaf.germ V (genericPoint S) hξ)).appTop ≫ w₁.appTop) = φ
    rw [← Category.assoc, key2, Category.assoc, key1]
    ext x
    exact congrArg (fun r => r x) hψ
  have hfs : S.fromSpecStalk (genericPoint S) =
      Spec.map (S.presheaf.germ V (genericPoint S) hξ) ≫ hV.fromSpec :=
    (hV.fromSpecStalk_eq_fromSpecStalk hξ).symm
  haveI : IsSimpleRing (S.presheaf.stalk (genericPoint S)) :=
    inferInstanceAs (IsSimpleRing S.functionField)
  have hres : IsIso (S.residue (genericPoint S)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(S.residue (genericPoint S)).hom.injective, S.residue_surjective _⟩
  refine ⟨w₁ ≫ inv (Spec.map (S.residue (genericPoint S))), ?_⟩
  rw [Scheme.fromSpecResidueField, Category.assoc, IsIso.inv_hom_id_assoc, hfs,
    ← Category.assoc, hw₁, hv₁]

end KLOS.Neron.Spec.R2.Dense

end
