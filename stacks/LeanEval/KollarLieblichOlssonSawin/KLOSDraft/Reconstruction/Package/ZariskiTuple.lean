module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# Generic tuples (Zariski toolkit consequence, Z1/Z3)

For nonempty Zariski-open `U ⊆ V` and `G ⊆ V × V`, general `m`-tuples have all entries in `U` and all
pairs of distinct entries in `G`.  Proof: preimages of nonempty opens under the surjective linear maps
`v ↦ vᵢ`, `v ↦ (vᵢ, vⱼ)` are nonempty open; finite intersections of nonempty opens over an infinite
field are nonempty (`IsZariskiOpen.inter_nonempty`).
-/

@[expose] public noncomputable section

open Module

namespace KLOS

section

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem finiteDimensional_of_isZariskiOpen {U : Set V} (h : IsZariskiOpen (k := k) U) :
    FiniteDimensional k V := by
  obtain ⟨n, b, _, _⟩ := h
  exact Module.Finite.of_basis b

theorem IsZariskiClosed.preimage_linear [FiniteDimensional k W] [FiniteDimensional k V]
    (f : W →ₗ[k] V) {S : Set V} (hS : IsZariskiClosed (k := k) S) :
    IsZariskiClosed (k := k) (f ⁻¹' S) := by
  classical
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  obtain ⟨T, rfl⟩ := hS.exists_basis b
  have key : ∀ (p : MvPolynomial (Fin (finrank k V)) k) (w : W),
      MvPolynomial.eval (fun i => b.repr (f w) i)  p =
      MvPolynomial.eval (fun j => c.repr w j)
        (MvPolynomial.bind₁ (fun i : Fin (finrank k V) =>
          ∑ j, MvPolynomial.C (b.repr (f (c j)) i) * MvPolynomial.X j) p) := by
    intro p w
    have h1 : ∀ i, b.repr (f w) i = ∑ j, c.repr w j * b.repr (f (c j)) i := by
      intro i
      have := congrArg (fun w => b.repr (f w) i) (c.sum_repr w)
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul] at this
      exact this.symm
    have := MvPolynomial.aeval_bind₁ (R := k) (S := k) (fun j => c.repr w j)
      (fun i : Fin (finrank k V) => ∑ j, MvPolynomial.C (b.repr (f (c j)) i) * MvPolynomial.X j) p
    have hf : (fun i : Fin (finrank k V) => MvPolynomial.aeval (fun j => c.repr w j)
        (∑ j, MvPolynomial.C (b.repr (f (c j)) i) * MvPolynomial.X j)) =
        fun i => b.repr (f w) i := by
      ext i
      simp [h1, mul_comm]
    rw [hf] at this
    exact this.symm
  have : f ⁻¹' {v : V | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0} =
      {w : W | ∀ q ∈ (fun p => MvPolynomial.bind₁ (fun i : Fin (finrank k V) =>
          ∑ j, MvPolynomial.C (b.repr (f (c j)) i) * MvPolynomial.X j) p) '' T,
        MvPolynomial.eval (fun j => c.repr w j) q = 0} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun p _ => by rw [key]
  rw [this]
  exact isZariskiClosed_of_basis c _

theorem IsZariskiOpen.preimage_linear [FiniteDimensional k W] [FiniteDimensional k V]
    (f : W →ₗ[k] V) {S : Set V} (hS : IsZariskiOpen (k := k) S) :
    IsZariskiOpen (k := k) (f ⁻¹' S) := by
  have := IsZariskiClosed.preimage_linear f hS
  rwa [IsZariskiOpen, ← Set.preimage_compl]

theorem IsZariskiClosed.union' [Infinite k] [FiniteDimensional k V] {S S' : Set V}
    (h : IsZariskiClosed (k := k) S) (h' : IsZariskiClosed (k := k) S') :
    IsZariskiClosed (k := k) (S ∪ S') := by
  classical
  let b := Module.finBasis k V
  obtain ⟨T, rfl⟩ := h.exists_basis b
  obtain ⟨T', rfl⟩ := h'.exists_basis b
  have : {v : V | ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0} ∪
      {v : V | ∀ p ∈ T', MvPolynomial.eval (fun i => b.repr v i) p = 0} =
      {v : V | ∀ q ∈ (fun x : _ × _ => x.1 * x.2) '' (T ×ˢ T'),
        MvPolynomial.eval (fun i => b.repr v i) q = 0} := by
    ext v
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) q ⟨⟨p, p'⟩, ⟨hp, hp'⟩, rfl⟩
      · simp [h p hp]
      · simp [h p' hp']
    · intro h
      by_contra hn
      simp only [not_or, not_forall] at hn
      obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hn
      have := h (p * q) ⟨(p, q), ⟨hp, hq⟩, rfl⟩
      rw [map_mul] at this
      exact mul_ne_zero hp0 hq0 this
  rw [this]
  exact isZariskiClosed_of_basis b _

theorem IsZariskiClosed.iInter [FiniteDimensional k V] {ι : Sort*} {S : ι → Set V}
    (h : ∀ i, IsZariskiClosed (k := k) (S i)) : IsZariskiClosed (k := k) (⋂ i, S i) := by
  classical
  let b := Module.finBasis k V
  choose T hT using fun i => (h i).exists_basis b
  have : (⋂ i, S i) = {v : V | ∀ p ∈ ⋃ i, T i,
      MvPolynomial.eval (fun j => b.repr v j) p = 0} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq, forall_exists_index]
    constructor
    · intro hv p i hp
      have := hv i
      rw [hT i] at this
      exact this p hp
    · intro hv i
      rw [hT i]
      exact fun p hp => hv p i hp
  rw [this]
  exact isZariskiClosed_of_basis b _

theorem IsZariskiOpen.iUnion [FiniteDimensional k V] {ι : Sort*} {S : ι → Set V}
    (h : ∀ i, IsZariskiOpen (k := k) (S i)) : IsZariskiOpen (k := k) (⋃ i, S i) := by
  have := IsZariskiClosed.iInter (fun i => h i)
  rwa [IsZariskiOpen, Set.compl_iUnion]

theorem IsZariskiOpen.inter' [Infinite k] [FiniteDimensional k V] {S S' : Set V}
    (h : IsZariskiOpen (k := k) S) (h' : IsZariskiOpen (k := k) S') :
    IsZariskiOpen (k := k) (S ∩ S') := by
  have := IsZariskiClosed.union' h h'
  rwa [IsZariskiOpen, Set.compl_inter]

theorem isZariskiOpen_univ [FiniteDimensional k V] : IsZariskiOpen (k := k) (Set.univ : Set V) := by
  have : (Set.univ : Set V)ᶜ = {v : V | ∀ p ∈ ({1} : Set (MvPolynomial (Fin (finrank k V)) k)),
      MvPolynomial.eval (fun i => (Module.finBasis k V).repr v i) p = 0} := by
    ext v; simp
  rw [IsZariskiOpen, this]
  exact isZariskiClosed_of_basis _ _

/-- Finite intersections of nonempty Zariski-open sets are open and nonempty. -/
theorem isZariskiOpen_biInter_nonempty [Infinite k] [FiniteDimensional k V] {ι : Type*}
    (s : Finset ι) (U : ι → Set V) (hU : ∀ i, IsZariskiOpen (k := k) (U i))
    (hU0 : ∀ i, (U i).Nonempty) :
    IsZariskiOpen (k := k) (⋂ i ∈ s, U i) ∧ (⋂ i ∈ s, U i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isZariskiOpen_univ (k := k) (V := V), by simp⟩
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    exact ⟨(hU a).inter' ih.1, (hU a).inter_nonempty ih.1 (hU0 a) ih.2⟩

end

/-- The `GL₂`-translates of a set of pairs: linear map `(p₁,p₂) ↦ (a p₁ + b p₂, c p₁ + d p₂)`. -/
def pairTransform {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (m : k × k × k × k) :
    (V × V) →ₗ[k] (V × V) :=
  LinearMap.prod (m.1 • LinearMap.fst k V V + m.2.1 • LinearMap.snd k V V)
    (m.2.2.1 • LinearMap.fst k V V + m.2.2.2 • LinearMap.snd k V V)

theorem pairTransform_apply {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (m : k × k × k × k) (p : V × V) :
    pairTransform m p = (m.1 • p.1 + m.2.1 • p.2, m.2.2.1 • p.1 + m.2.2.2 • p.2) := rfl

/-- Lines spanned by pairs from `G`, as a union of translates of `G`. -/
theorem lines_eq_iUnion {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (G : Set (V × V)) (hG : ∀ q ∈ G, LinearIndependent k ![q.1, q.2]) :
    {p : V × V | LinearIndependent k ![p.1, p.2] ∧
      ∃ q ∈ G, Submodule.span k {p.1, p.2} = Submodule.span k {q.1, q.2}} =
    ⋃ m : k × k × k × k, pairTransform m ⁻¹' G := by
  ext ⟨p1, p2⟩
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨-, ⟨f, g⟩, hq, hspan⟩
    have hf : f ∈ Submodule.span k {p1, p2} := by
      rw [hspan]; exact Submodule.subset_span (by simp)
    have hg : g ∈ Submodule.span k {p1, p2} := by
      rw [hspan]; exact Submodule.subset_span (by simp)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hf
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hg
    refine ⟨(a, b, c, d), ?_⟩
    rw [pairTransform_apply]
    show (a • p1 + b • p2, c • p1 + d • p2) ∈ G
    rw [hab, hcd]
    exact hq
  · rintro ⟨⟨a, b, c, d⟩, hm⟩
    rw [pairTransform_apply] at hm
    set f := a • p1 + b • p2 with hf
    set g := c • p1 + d • p2 with hg
    have hle : Submodule.span k {f, g} ≤ Submodule.span k {p1, p2} := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hfg : LinearIndependent k ![f, g] := (hG (f, g) hm :)
    have hr1 : ({f, g} : Set V) = Set.range ![f, g] := by
      ext x; simp [Fin.exists_fin_two, or_comm, eq_comm]
    have hr2 : ({p1, p2} : Set V) = Set.range ![p1, p2] := by
      ext x; simp [Fin.exists_fin_two, or_comm, eq_comm]
    have h2 : Module.finrank k (Submodule.span k {f, g}) = 2 := by
      have := finrank_span_eq_card hfg
      rw [hr1]
      simpa using this
    have h3 : Module.finrank k (Submodule.span k {p1, p2}) ≤ 2 := by
      rw [hr2]
      have := finrank_range_le_card (R := k) ![p1, p2]
      rw [Fintype.card_fin] at this
      exact this
    have hfin : FiniteDimensional k (Submodule.span k {f, g}) := by
      rw [hr1]; exact Module.Finite.span_of_finite k (Set.finite_range _)
    have hfin2 : FiniteDimensional k (Submodule.span k {p1, p2}) := by
      rw [hr2]; exact Module.Finite.span_of_finite k (Set.finite_range _)
    have heq : Submodule.span k {f, g} = Submodule.span k {p1, p2} :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    refine ⟨?_, (f, g), hm, heq.symm⟩
    rw [linearIndependent_iff_card_eq_finrank_span]
    rw [← hr2]
    simp only [Fintype.card_fin, Set.finrank]
    have : Module.finrank k (Submodule.span k {p1, p2}) = 2 := by rw [← heq]; exact h2
    omega

theorem exists_open_tuple {κ V : Type*} [Field κ] [Infinite κ] [AddCommGroup V] [Module κ V]
    (m : ℕ) (U : Set V) (hU : IsZariskiOpen (k := κ) U) (hU0 : U.Nonempty) (G : Set (V × V))
    (hG : IsZariskiOpen (k := κ) G) (hG0 : G.Nonempty) :
    ∃ T : Set (Fin m → V), IsZariskiOpen (k := κ) T ∧ T.Nonempty ∧
      ∀ v ∈ T, (∀ i, v i ∈ U) ∧ ∀ i j, i ≠ j → (v i, v j) ∈ G := by
  classical
  haveI : FiniteDimensional κ V := finiteDimensional_of_isZariskiOpen hU
  let ι := Fin m ⊕ {p : Fin m × Fin m // p.1 ≠ p.2}
  let F : ι → Set (Fin m → V) := fun
    | Sum.inl i => (LinearMap.proj i : (Fin m → V) →ₗ[κ] V) ⁻¹' U
    | Sum.inr p => ((LinearMap.proj p.1.1 : (Fin m → V) →ₗ[κ] V).prod
        (LinearMap.proj p.1.2 : (Fin m → V) →ₗ[κ] V)) ⁻¹' G
  have hF : ∀ a, IsZariskiOpen (k := κ) (F a) := by
    rintro (i | p)
    · exact IsZariskiOpen.preimage_linear _ hU
    · exact IsZariskiOpen.preimage_linear _ hG
  have hF0 : ∀ a, (F a).Nonempty := by
    rintro (i | p)
    · obtain ⟨u, hu⟩ := hU0
      exact ⟨fun _ => u, hu⟩
    · obtain ⟨⟨u, w⟩, huw⟩ := hG0
      refine ⟨fun j => if j = p.1.1 then u else w, ?_⟩
      simp [F, p.2.symm, huw, LinearMap.prod_apply]
  obtain ⟨h1, h2⟩ := isZariskiOpen_biInter_nonempty (k := κ) Finset.univ F hF hF0
  refine ⟨_, h1, h2, fun v hv => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · have := Set.mem_iInter₂.1 hv (Sum.inl i) (Finset.mem_univ _)
    exact this
  · have := Set.mem_iInter₂.1 hv (Sum.inr ⟨(i, j), hij⟩) (Finset.mem_univ _)
    exact this

end KLOS

end
