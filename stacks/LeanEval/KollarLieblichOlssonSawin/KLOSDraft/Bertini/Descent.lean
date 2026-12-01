module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.OrbitDecomposition

set_option maxSynthPendingDepth 3

/-!
# Galois descent of irreducibility (book 10.1.8(3))

`X` an integral `k`-scheme (locally of finite type), `K` an algebraic closure of the field `k` of
characteristic `0`, `C` an irreducible component of `X_K`, `Z ⊆ X` closed. If `C ∩ π⁻¹(Z)` is
irreducible then `Z` is irreducible. Proof: `Gal(K/k)` acts transitively on the components of
`X_K` (StacksDraft `exists_finite_single_orbit_decomposition`, Stacks 04KZ), and `π` is invariant
under it and surjective.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The base change `X_K = X ×_k Spec K`. -/
abbrev baseChange (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- The projection `X_K → X` (as a map of underlying types). -/
def baseChangeProj (K : Type u) [Field K] [Algebra k K] : baseChange f K → X :=
  (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : baseChange f K ⟶ X)

/-- **Book 10.1.8(3)** (Galois descent of irreducibility). `X` an integral `k`-scheme locally of
finite type, `K/k` an algebraic closure, `C` an irreducible component of `X_K`, `Z ⊆ X` closed.
If `C ∩ π⁻¹(Z)` is irreducible then `Z` is irreducible. -/
theorem irreducible_of_irreducible_component_inter [CharZero k] [IsIntegral X]
    [LocallyOfFiniteType f] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (Z : Set X) (hZ : IsClosed Z)
    (C : Set (baseChange f K)) (hC : C ∈ irreducibleComponents (baseChange f K))
    (h : IsIrreducible (C ∩ (baseChangeProj f K) ⁻¹' Z)) :
    IsIrreducible Z := by
  haveI : IsSepClosure k K := IsSepClosure.of_isAlgClosure_of_perfectField k K
  let X' : Over (Spec (.of k)) := Over.mk f
  have hT : (Set.univ : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton]; rfl
  haveI : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType f)
  obtain ⟨s, hsne, hs, horb⟩ := exists_finite_single_orbit_decomposition (k := k) (K := K) X'
    ⟨Set.univ, hT⟩
  set π : baseChange f K → X := baseChangeProj f K with hπ
  have hcover : ∀ x : baseChange f K, ∃ Z' ∈ s, x ∈ Z'.1 := by
    intro x
    have hx : x ∈ ⋃ Z ∈ s, (Z.1 : Set (baseChange f K)) := by
      rw [← hs]; exact Set.mem_univ _
    obtain ⟨Z', hZ', hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨Z', hZ', hx⟩
  obtain ⟨Z0, hZ0s, hZ0C⟩ : ∃ Z0 ∈ s, Z0.1 = C := by
    have hmem := mem_of_subset_sUnion_irreducibleComponents C hC
      ((fun Z' : (galoisActionOnGeometricIrreducibleComponents k K X').V => Z'.1) '' (s : Set _))
      (s.finite_toSet.image _)
      (by rintro _ ⟨Z', _, rfl⟩; exact Z'.2) (by
        intro x _
        obtain ⟨Z', hZ's, hx⟩ := hcover x
        exact ⟨Z'.1, ⟨Z', hZ's, rfl⟩, hx⟩)
    obtain ⟨Z', hZ's, hZ'C⟩ := hmem
    exact ⟨Z', hZ's, hZ'C⟩
  have hπσ : ∀ σ x, baseChangeProj f K
      (Scheme.forget.map ((galoisActionOnBaseChange k K X').ρ σ).asHom x) = baseChangeProj f K x := by
    intro σ x
    have : ((galoisActionOnBaseChange k K X').ρ σ).asHom ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
      simp only [galoisActionOnBaseChange]
      exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    exact congrArg (fun g => (g : baseChange f K ⟶ X) x) this
  have horbit : ∀ Z' ∈ s, ∃ σ, (Z'.1 : Set (baseChange f K)) =
      (fun x => Scheme.forget.map ((galoisActionOnBaseChange k K X').ρ σ).asHom x) '' C := by
    intro Z' hZ'
    obtain ⟨σ, hσ⟩ := horb Z0 hZ0s Z' hZ'
    refine ⟨σ, ?_⟩
    rw [← hσ, galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe, hZ0C]
  have hsurj : Function.Surjective (baseChangeProj f K) :=
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective
  have hcont : Continuous (baseChangeProj f K) :=
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).continuous
  have aux : ∀ A : Set X, C ∩ baseChangeProj f K ⁻¹' Z ⊆ baseChangeProj f K ⁻¹' A → Z ⊆ A := by
    intro A hA z hz
    obtain ⟨y, rfl⟩ := hsurj z
    obtain ⟨Z', hZ', hy⟩ := hcover y
    obtain ⟨σ, hσ⟩ := horbit Z' hZ'
    rw [hσ] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    rw [hπσ] at hz ⊢
    exact hA ⟨hc, hz⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, _, hx⟩ := h.1
    exact ⟨_, hx⟩
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro A B hA hB hZAB
    have hpre := h.isPreirreducible
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
    have := hpre (baseChangeProj f K ⁻¹' A) (baseChangeProj f K ⁻¹' B) (hA.preimage hcont)
      (hB.preimage hcont) (fun x hx => hZAB hx.2)
    rcases this with h1 | h1
    · exact Or.inl (aux A h1)
    · exact Or.inr (aux B h1)
