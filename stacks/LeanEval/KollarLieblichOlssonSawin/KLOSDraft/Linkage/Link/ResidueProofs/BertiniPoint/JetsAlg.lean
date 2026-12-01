module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Linear

set_option maxSynthPendingDepth 3

/-!
# Pure algebra for `jets_general`

If a `k`-linear map `τ : V → A` into a local `k`-algebra has image generating `𝔪_A` and
`π : A ↠ S` is a surjective local `k`-algebra map, then the classes of `π ∘ τ` in `𝔪_S/𝔪_S²`
span it over `κ(S)`, and hence (`isGeneral_linearIndependent`) general tuples of `V` map to
`κ(S)`-linearly independent tuples.
-/

@[expose] public noncomputable section

open IsLocalRing

universe u v

namespace KLOS.Link.Res.BP

section

variable {k : Type u} [Field k] {A S : Type u} [CommRing A] [IsLocalRing A] [CommRing S]
  [IsLocalRing S] [Algebra k A] [Algebra k S] (π : A →ₐ[k] S)

theorem bpJet_map_maximalIdeal (hπ : Function.Surjective π) [IsLocalHom π] :
    (maximalIdeal A).map π = maximalIdeal S := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact (mem_nonunits_iff.mp ha) (isUnit_of_map_unit π a h)
  · intro x hx
    obtain ⟨a, rfl⟩ := hπ x
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact (mem_nonunits_iff.mp hx) (h.map π)

variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (τ : V →ₗ[k] A) (hτ : ∀ v, τ v ∈ maximalIdeal A)

/-- The `k`-linear map `V → 𝔪_S/𝔪_S²` induced by `π ∘ τ`. -/
def bpJetPhi (hπ : Function.Surjective π) [IsLocalHom π] : V →ₗ[k] CotangentSpace S where
  toFun v := (maximalIdeal S).toCotangent
    ⟨π (τ v), by rw [← bpJet_map_maximalIdeal π hπ]; exact Ideal.mem_map_of_mem _ (hτ v)⟩
  map_add' a b := by
    rw [← map_add]; congr 1; ext; simp
  map_smul' c v := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    ext
    simp

theorem bpJetPhi_apply (hπ : Function.Surjective π) [IsLocalHom π] (v : V) (h : π (τ v) ∈ maximalIdeal S) :
    bpJetPhi π τ hτ hπ v = (maximalIdeal S).toCotangent ⟨π (τ v), h⟩ := rfl

theorem bpJetPhi_span [IsNoetherianRing S] (hπ : Function.Surjective π) [IsLocalHom π]
    (hspan : Ideal.span (Set.range τ) = maximalIdeal A) :
    Submodule.span (ResidueField S) (Set.range (bpJetPhi π τ hτ hπ)) = ⊤ := by
  have hmem : ∀ v, π (τ v) ∈ maximalIdeal S := fun v => by
    rw [← bpJet_map_maximalIdeal π hπ]; exact Ideal.mem_map_of_mem _ (hτ v)
  let s : Set (maximalIdeal S) := Set.range fun v => (⟨π (τ v), hmem v⟩ : maximalIdeal S)
  have himg : (maximalIdeal S).toCotangent '' s = Set.range (bpJetPhi π τ hτ hπ) := by
    ext y; simp [s, bpJetPhi]
  rw [← himg, CotangentSpace.span_image_eq_top_iff]
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ Ideal.span (Set.range fun v => π (τ v)) := by
    rw [← bpJet_map_maximalIdeal π hπ] at hx
    rw [← hspan, Ideal.map_span, ← Set.range_comp] at hx
    exact hx
  have hle : Ideal.span (Set.range fun v => π (τ v)) ≤ maximalIdeal S :=
    Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hmem v)
  have key : ∀ y (hy : y ∈ Ideal.span (Set.range fun v => π (τ v))) (h : y ∈ maximalIdeal S),
      (⟨y, h⟩ : maximalIdeal S) ∈ Submodule.span S s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      intro h
      exact Submodule.subset_span ⟨v, rfl⟩
    | zero => intro h; exact Submodule.zero_mem _
    | add a b ha hb iha ihb =>
      intro h
      exact (Submodule.add_mem _ (iha (hle ha)) (ihb (hle hb)) : _)
    | smul r a ha iha =>
      intro h
      exact Submodule.smul_mem _ r (iha (hle ha))
  exact key x hx' hx

include hτ in
theorem bpJet_isGeneral [IsNoetherianRing S] [Module.Finite k (ResidueField A)]
    (hπ : Function.Surjective π) [IsLocalHom π]
    (hspan : Ideal.span (Set.range τ) = maximalIdeal A) (c : ℕ)
    (hc : c ≤ Module.finrank (ResidueField S) (CotangentSpace S)) :
    KLOS.Bertini.IsGeneral (k := k) (V := Fin c → V) (fun s =>
      ∃ ht : ∀ i, π (τ (s i)) ∈ maximalIdeal S,
        LinearIndependent (ResidueField S)
          (fun i => (maximalIdeal S).toCotangent ⟨π (τ (s i)), ht i⟩)) := by
  haveI : FiniteDimensional k (ResidueField S) :=
    Module.Finite.of_surjective (ResidueField.mapAlgHom π).toLinearMap (by
      intro y
      obtain ⟨y, rfl⟩ := residue_surjective y
      obtain ⟨a, rfl⟩ := hπ y
      exact ⟨residue A a, rfl⟩)
  haveI : IsScalarTower k (ResidueField S) (CotangentSpace S) :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      rw [IsScalarTower.algebraMap_apply k S (ResidueField S), algebraMap_smul (ResidueField S),
        algebraMap_smul S]
  have h := isGeneral_linearIndependent (bpJetPhi π τ hτ hπ) (bpJetPhi_span π τ hτ hπ hspan) c hc
  refine h.mono fun s hs => ⟨fun i => by
    rw [← bpJet_map_maximalIdeal π hπ]; exact Ideal.mem_map_of_mem _ (hτ _), hs⟩

end
end KLOS.Link.Res.BP

end
