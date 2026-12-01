module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Chevalley
public import CFSG.HardMathSupport.Lang.D4Three.NormalForm
public import CFSG.RankThree.Chevalley.SteinbergCBTrialityPermModule

/-!
# Aut-form for the Chevalley group `D4(q) = PΩ⁺₈(q)` incl. triality (node `lf-autform`)

Carrier `adjointGroup Tag.D4 K`.  Corpus: `af_chev_pair_form` reduces to `β ∈ unipotentPairAut`,
`exists_perm_map_simple` gives the permutation `π` of the simple root subgroups,
`cartan_perm_eq_D4` shows it preserves the Cartan matrix, `permModuleMap` gives the graph
automorphism `afGraph` for any such `π`, and
`ordinary_Chevalley_root_pair_common_field_parameter` handles the `π = 1` remainder (all
characteristics).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- Automorphisms of `adjointGroup τ K` permuting the simple root subgroups by a Dynkin diagram
automorphism `π`, with parameter maps `c ↦ a_{πi} σ(c)` (positive) and `c ↦ a_{πi}⁻¹ σ(c)`
(negative): diagonal · graph · field.  They normalise `B`, `B⁻`, `T`. -/
@[expose] def chevStdDiagram (τ : Tag) (K : Type) [Field K] : Set (MulAut (adjointGroup τ K)) :=
  {γ | ∃ (π : Equiv.Perm (Fin τ.rank)) (a : Fin τ.rank → Kˣ) (σ : K ≃+* K),
    (∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) ∧
    ∀ i c, γ (adjX τ K i c) = adjX τ K (π i) ((a (π i) : K) * σ c) ∧
      γ (adjY τ K i c) = adjY τ K (π i) ((((a (π i))⁻¹ : Kˣ) : K) * σ c)}

open CFSG.RankThree.Chevalley in
/-- The graph automorphism of `adjointGroup τ K` attached to a Cartan-preserving `π`. -/
@[expose] noncomputable def afGraph {τ : Tag} (K : Type) [Field K] {π : Equiv.Perm (Fin τ.rank)}
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) : MulAut (adjointGroup τ K) :=
  mulAutRestrict (adjointGroup τ K) (MulAut.conj (permModuleMap hπ K))
    (map_conj_permModuleMap_adjointGroup hπ K)

section Graph

variable {τ : Tag} {K : Type} [Field K] {π : Equiv.Perm (Fin τ.rank)}
  (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j)

open CFSG.RankThree.Chevalley

theorem afGraph_adjX (i : Fin τ.rank) (c : K) :
    afGraph K hπ (adjX τ K i c) = adjX τ K (π i) c :=
  Subtype.ext (conj_permModuleMap_xUnit hπ K i c)

theorem afGraph_adjY (i : Fin τ.rank) (c : K) :
    afGraph K hπ (adjY τ K i c) = adjY τ K (π i) c :=
  Subtype.ext (conj_permModuleMap_yUnit hπ K i c)

theorem map_simplePosSubgroup_afGraph (i : Fin τ.rank) :
    (simplePosSubgroup τ K i).map (afGraph K hπ).toMonoidHom = simplePosSubgroup τ K (π i) :=
  map_simplePosSubgroup_of_adjX (f := fun c => c) Function.surjective_id (afGraph_adjX hπ i)

theorem map_simpleNegSubgroup_afGraph (i : Fin τ.rank) :
    (simpleNegSubgroup τ K i).map (afGraph K hπ).toMonoidHom = simpleNegSubgroup τ K (π i) :=
  map_simpleNegSubgroup_of_adjY (f := fun c => c) Function.surjective_id (afGraph_adjY hπ i)

include hπ in
/-- A pair-preserving automorphism whose root permutation preserves the Cartan matrix is
diagonal · graph · field (any characteristic). -/
theorem af_params_of_cartan_perm [Finite K] {β : MulAut (adjointGroup τ K)}
    (hβ : ∀ i, (simplePosSubgroup τ K i).map β.toMonoidHom = simplePosSubgroup τ K (π i) ∧
      (simpleNegSubgroup τ K i).map β.toMonoidHom = simpleNegSubgroup τ K (π i)) :
    ∃ (a : Fin τ.rank → Kˣ) (σ : K ≃+* K), ∀ i c,
      β (adjX τ K i c) = adjX τ K (π i) ((a (π i) : K) * σ c) ∧
      β (adjY τ K i c) = adjY τ K (π i) ((((a (π i))⁻¹ : Kˣ) : K) * σ c) := by
  have hζ : β * (afGraph K hπ)⁻¹ ∈ rootPairAut τ K := by
    refine mem_rootPairAut.2 fun i => ?_
    obtain ⟨j, rfl⟩ := π.surjective i
    refine ⟨?_, ?_⟩
    · rw [map_toMonoidHom_mul_mulAut, map_inv_toMonoidHom_of_map_eq
        (map_simplePosSubgroup_afGraph hπ j), (hβ j).1]
    · rw [map_toMonoidHom_mul_mulAut, map_inv_toMonoidHom_of_map_eq
        (map_simpleNegSubgroup_afGraph hπ j), (hβ j).2]
  obtain ⟨p, hp, -⟩ := (ordinary_Chevalley_root_pair_common_field_parameter τ K).1 _ hζ
  refine ⟨p.1, p.2, fun i c => ⟨?_, ?_⟩⟩
  · have e : β (adjX τ K i c) = (β * (afGraph K hπ)⁻¹) (afGraph K hπ (adjX τ K i c)) := by
      rw [MulAut.mul_apply, MulAut.inv_apply_self]
    rw [e, afGraph_adjX, (hp _).1]
  · have e : β (adjY τ K i c) = (β * (afGraph K hπ)⁻¹) (afGraph K hπ (adjY τ K i c)) := by
      rw [MulAut.mul_apply, MulAut.inv_apply_self]
    rw [e, afGraph_adjY, (hp _).2.1]

end Graph

theorem af_D4_std_form (K : Type) [Field K] [Finite K] (α : MulAut (adjointGroup Tag.D4 K)) :
    ∃ γ ∈ chevStdDiagram Tag.D4 K, ∃ g : adjointGroup Tag.D4 K, α = MulAut.conj g * γ := by
  obtain ⟨c, β, hβ, rfl⟩ := af_chev_pair_form Tag.D4 K α
  obtain ⟨π, hπ⟩ := exists_perm_map_simple hβ
  have hcart : ∀ i j, Tag.D4.cartan (π i) (π j) = Tag.D4.cartan i j :=
    CFSG.HardMathSupport.Lang.D4Three.cartan_perm_eq_D4 (fun i => (hπ i).1)
  obtain ⟨a, σ, ha⟩ := af_params_of_cartan_perm hcart hπ
  exact ⟨β, ⟨π, a, σ, hcart, ha⟩, c, rfl⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
