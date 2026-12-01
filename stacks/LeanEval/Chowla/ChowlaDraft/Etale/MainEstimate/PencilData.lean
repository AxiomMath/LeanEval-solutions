module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.BadPointCount
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Base
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Boundary
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.LocalAcyclic
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.SpecialFibre
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.GenericFibre
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.MilnorLocal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The specialization data of the pencil `c ↦ U_{f + cT^t, t}` at `c = 0` (node N1-data)

Let `k` be algebraically closed, `g = ∏_{α ∈ αs} (T - α)` squarefree, `f ∈ k[T]`, `t ≤ deg g`.
The pencil `c ↦ U_{f + c T^t, t} = {h : deg h < t, N_g(f + h + c T^t) ≠ 0}` with its quadratic
Kummer sheaf, compactified in `ℙ^t`, base-changed to the strict henselization of the `c`-line at
`c = 0`, is the input of the specialization long exact sequence (VC,
`VanishingCycles.exists_longExactAb_specialization`):

* special fibre: `U_{f,t}`, cohomology `Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f t) 0)`;
* geometric generic fibre: by GEN (Lemma 2.5, `Pencil.pencil_isIso_specialization`) its cohomology
  is that of the monic fibre `c₁ = 0, c₂ = 1`, i.e. `Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1)`;
* non-locally-acyclic points: the bad points `(h₀, 0)` (`t < #{α : f(α) + h₀(α) = 0}`, Lemma 2.4),
  all in the boundary (so `K = j_! L` has zero stalk there), with Milnor fibres the affine ones
  `Kummer.Hmil` of the pencil `𝔸^{t+1} → 𝔸¹` at `badPoint h₀`.

`exists_pencilData` is the geometric node, assembled from the sub-lemmas d1–d7 (`Base`, `Family`,
`LocalAcyclic`, `Boundary`, `SpecialFibre`, `GenericFibre`, `MilnorLocal`; see `BLUEPRINT-N1.md`);
the resulting long exact sequence is `exists_longExactAb_pencil` (MainEstimate/Geometric.lean).
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Reindexing a product of additive groups along an equivalence. -/
def piCongrLeftAdd {ι κ : Type*} (e : ι ≃ κ) {A : κ → Type*} [∀ c, AddCommGroup (A c)] :
    (∀ i, A (e i)) ≃+ ∀ c, A c :=
  { Equiv.piCongrLeft A e with
    map_add' := fun x y => by
      ext c
      obtain ⟨i, rfl⟩ := e.surjective c
      simp [Equiv.piCongrLeft_apply_apply] }

open VanishingCycles PencilData in
/-- **N1-data.** The specialization data of the pencil `c ↦ U_{f + cT^t, t}` at `c = 0`: a proper
morphism `f' : X ⟶ S` (`X = ℙ^t_S`, `S` the strict henselization of the `c`-line at `0`), the
torsion, bounded below complex `K = j_! L`, the finite set `C` of bad points, the local acyclicity
off `C`, the vanishing of the stalks of `K` on `C`, and the identifications of the three terms of
the specialization sequence with `Kummer.Hc` of the special fibre, `Kummer.Hc` of the monic fibre,
and the product of the affine Milnor fibre cohomologies `Kummer.Hmil` at the bad points.
See `BLUEPRINT-N1.md` for the decomposition. -/
theorem exists_pencilData [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (htd : t ≤ Multiset.card αs)
    (mc : ∀ h₀ : BadSet αs f t, Kummer.MilnorChoice t (badPoint h₀.1)) :
    ∃ (X S T Z : Scheme.{u}) (f' : X ⟶ S) (η : T ⟶ S) (ι : Z ⟶ X) (_ : IsProper f')
      (_ : SpecializationSetup f' η ι) (B : BigEtaleSite.{u}) (hX : B.Contains X)
      (hS : B.Contains S) (K : smallEtaleDerivedCategory X) (_ : (ℓ : ℤ) • 𝟙 K = 0)
      (m₁ : ℤ) (_ : K.IsGE m₁)
      (C : Set Z) (_ : C.Finite)
      (_ : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
        IsLocallyAcyclicAt B hX hS f' K (z.map ι))
      (_ : ∀ z : GeometricPoint Z, Set.range z.hom ⊆ C →
        IsZero ((smallEtaleDerivedStalkAb (z.map ι).hom).obj K))
      (m : ∀ c : C, MilnorFibreData (f := f') (η := η) ι B hX hS c.1),
      (∀ i, Nonempty (cohomologyGroup Z ((smallEtaleDerivedPullbackAb ι).obj K) i ≃+
        Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f t) 0) hk i)) ∧
      (∀ i, Nonempty (cohomologyGroup (genericFibre f' η)
        ((smallEtaleDerivedPullbackAb (genericFibreToSource f' η)).obj K) i ≃+
        Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)) ∧
      (∀ i, Nonempty ((∀ c : C, cohomologyGroup (m c).fibre
          (MilnorFibreData.restrict f' η ι (m c) K) i) ≃+
        ∀ h₀ : BadSet αs f t, Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i)) := by
  classical
  have hc := Equiv.ofInjective _ (badPointZ_injective k αs f t)
  refine ⟨famX k αs f t, baseS k, baseT k, famZ k αs f t, famF k αs f t, baseη k, famι k αs f t,
    inferInstance, famSetup k αs f t, famSite k αs f t, famSite_containsX k αs f t,
    famSite_containsS k αs f t, famK k αs f t ℓ, famK_killed k αs f t ℓ, 0,
    famK_isGE k αs f t ℓ, badSetZ k αs f t, finite_badSetZ k αs f t hnd,
    fun z hz => famK_isLocallyAcyclicAt hℓ2 hk hℓK hnd f htd z hz,
    fun z hz => isZero_stalk_famK_badSet k αs f t ℓ z hz,
    fun c => milnorData k αs f t c, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact specialFibre_cohomology hk hℓK hnd f htd i
  · exact genericFibre_cohomology hℓ2 hk hℓK hnd f htd i
  · exact ⟨(piCongrLeftAdd (Equiv.ofInjective _ (badPointZ_injective k αs f t))).symm.trans
      (AddEquiv.piCongrRight fun h₀ => (milnorLocal hk hℓK hnd f htd mc h₀ _ i).some)⟩

end LocalModel
end ChowlaDraft
