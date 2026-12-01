module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalSum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.GenericBasis
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Assembly

set_option maxSynthPendingDepth 3

/-!
# Core of the definable fundamental theorem

For a generic basis `x`, the set `O x` of vectors all of whose coordinates are nonzero and such
that the lines between sub-sums of `Σ cᵢ xᵢ` are good, is open and nonempty, and `φ = ℙ(ψ)` on it.
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

omit [Field k₂] [AddCommGroup V₂] [Module k₂ V₂] in
lemma isZariskiOpen_finset_forall [Infinite k₁] [FiniteDimensional k₁ V₁] {ι : Type*}
    (s : Finset ι) (U : ι → Set V₁) (h : ∀ i ∈ s, IsZariskiOpen (k := k₁) (U i)) :
    IsZariskiOpen (k := k₁) {v | ∀ i ∈ s, v ∈ U i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isZariskiOpen_univ' (k := k₁) (V := V₁)
  | insert a s ha ih =>
    have hset : {v | ∀ i ∈ insert a s, v ∈ U i} = U a ∩ {v | ∀ i ∈ s, v ∈ U i} := by
      ext x; simp
    rw [hset]
    exact (h a (Finset.mem_insert_self _ _)).inter
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {n : ℕ}

/-- The linear map `v ↦ (Σ_{S₁} cᵢ xᵢ, Σ_{S₂} cᵢ xᵢ)` in terms of coordinates. -/
def coordSumMap (x : Basis (Fin n) k₁ V₁) (S1 S2 : Finset (Fin n)) : V₁ →ₗ[k₁] V₁ × V₁ :=
  LinearMap.prod (∑ i ∈ S1, (x.coord i).smulRight (x i)) (∑ i ∈ S2, (x.coord i).smulRight (x i))

lemma coordSumMap_apply (x : Basis (Fin n) k₁ V₁) (S1 S2 : Finset (Fin n)) (v : V₁) :
    coordSumMap x S1 S2 v =
      (∑ i ∈ S1, x.repr v i • x i, ∑ i ∈ S2, x.repr v i • x i) := by
  simp [coordSumMap]

/-- The open set on which the formula `φ = ℙ(ψ)` is established. -/
def Oset (L : Set (Submodule k₁ V₁)) (x : Basis (Fin n) k₁ V₁) : Set V₁ :=
  {v | (∀ j, x.repr v j ≠ 0) ∧ ∀ S1 S2 : Finset (Fin n), Disjoint S1 S2 → S1.Nonempty →
    S2.Nonempty → GoodPair L (∑ i ∈ S1, x.repr v i • x i) (∑ i ∈ S2, x.repr v i • x i)}

section
variable [Infinite k₁] [FiniteDimensional k₁ V₁]

lemma Oset_open (hLo : IsOpenLines L) (x : Basis (Fin n) k₁ V₁) :
    IsZariskiOpen (k := k₁) (Oset L x) := by
  classical
  have h1 : IsZariskiOpen (k := k₁) {v : V₁ | ∀ j ∈ (Finset.univ : Finset (Fin n)),
      v ∈ {v : V₁ | x.coord j v ≠ 0}} :=
    isZariskiOpen_finset_forall _ _ (fun j _ => isZariskiOpen_ne_zero (x.coord j))
  have h2 : IsZariskiOpen (k := k₁) {v : V₁ | ∀ p ∈ (Finset.univ : Finset (Finset (Fin n) ×
      Finset (Fin n))), v ∈ (if Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty then
        {v : V₁ | GoodPair L (∑ i ∈ p.1, x.repr v i • x i) (∑ i ∈ p.2, x.repr v i • x i)}
      else Set.univ)} := by
    refine isZariskiOpen_finset_forall _ _ (fun p _ => ?_)
    split_ifs
    · have := IsZariskiOpen.preimage_affine hLo (coordSumMap x p.1 p.2) 0
      convert this using 1
      ext v
      simp [coordSumMap_apply, goodPair_iff_mem]
    · exact isZariskiOpen_univ'
  convert h1.inter h2 using 1
  ext v
  simp only [Oset, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_univ, true_implies,
    Basis.coord_apply, Prod.forall]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨ha, fun S1 S2 => ?_⟩
    split_ifs with h
    · exact hb S1 S2 h.1 h.2.1 h.2.2
    · trivial
  · rintro ⟨ha, hb⟩
    refine ⟨ha, fun S1 S2 hd h1 h2 => ?_⟩
    have := hb S1 S2
    rwa [if_pos ⟨hd, h1, h2⟩] at this

lemma Oset_nonempty (x : Basis (Fin n) k₁ V₁)
    (hH : ∀ S1 S2 : Finset (Fin n), Disjoint S1 S2 → S1.Nonempty → S2.Nonempty →
      GoodPair L (∑ i ∈ S1, x i) (∑ i ∈ S2, x i)) : (∑ i, x i) ∈ Oset L x := by
  have hrepr : ∀ j, x.repr (∑ i, x i) j = 1 := by
    intro j
    simp [map_sum, Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine ⟨fun j => by rw [hrepr]; exact one_ne_zero, fun S1 S2 hd h1 h2 => ?_⟩
  simpa [hrepr] using hH S1 S2 hd h1 h2

end

lemma corr_of_mem_Oset [DecidableEq (Fin n)] (hn : 0 < n) (D : LineData φ L)
    (x : Basis (Fin n) k₁ V₁) {x' : Fin n → V₂}
    (h1 : ∀ i, Corr φ (x i) (x' i)) (ρ : k₁ →+* k₂)
    (hρ : ∀ i j, i ≠ j → ∀ a : k₁, Corr φ (a • x i + x j) (ρ a • x' i + x' j))
    {v : V₁} (hv : v ∈ Oset L x) :
    Corr φ v (semilinearOfBasis x ρ x' v) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := corr_sum_loc D x.linearIndependent h1 ρ hρ (fun j => x.repr v j) hv.2 n
    Finset.univ (by simp) Finset.univ_nonempty (fun i _ => hv.1 i)
  rwa [x.sum_repr v, ← semilinearOfBasis_apply] at this

end KLOS

end
