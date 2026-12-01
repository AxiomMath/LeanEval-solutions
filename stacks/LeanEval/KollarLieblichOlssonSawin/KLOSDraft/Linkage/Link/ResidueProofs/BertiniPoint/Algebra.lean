module

public import StacksFrontier.RingTheory.RegularLocalRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Commutative algebra for the Bertini-through-a-point nodes (`BertiniPoint.lean`)

* `regular_quotient_of_cotangent_indep`: a regular local ring modulo elements of the maximal ideal that
  are linearly independent in the cotangent space `𝔪/𝔪²` is again regular (and a domain).
* `span_eq_maximalIdeal_of_cotangent`: `a ∈ 𝔪`, `(a) + 𝔪² = 𝔪` implies `(a) = 𝔪` (Nakayama).
-/

@[expose] public noncomputable section

open IsLocalRing

universe u

namespace KLOS.Link.Res.BP

/-- A linearly independent family can be extended to a spanning family
(adapted from `StacksDraft.RingTheory.RegularLocalRing.Basic`, where it is private). -/
theorem bpAlg_exists_span_union_eq_top {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n : ℕ} {a : Fin n → V} (ha : LinearIndependent K a) :
    ∃ b : Fin (Module.finrank K V - n) → V,
      Submodule.span K (Set.range a ∪ Set.range b) = ⊤ := by
  set W := Submodule.span K (Set.range a) with hW
  have hq : Module.finrank K (V ⧸ W) = Module.finrank K V - n := by
    have h1 : Module.finrank K W = n := by
      rw [hW, finrank_span_eq_card ha, Fintype.card_fin]
    have := Submodule.finrank_quotient_add_finrank W
    omega
  set B := (Module.finBasis K (V ⧸ W)).reindex (finCongr hq) with hB
  set b : Fin (Module.finrank K V - n) → V :=
    fun j => Function.surjInv W.mkQ_surjective (B j) with hb
  have hmap : (Submodule.span K (Set.range a ∪ Set.range b)).map W.mkQ = ⊤ := by
    rw [Submodule.map_span]
    refine top_le_iff.mp (B.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨b j, Or.inr ⟨j, rfl⟩, Function.surjInv_eq _ _⟩
  have hker : LinearMap.ker W.mkQ ≤ Submodule.span K (Set.range a ∪ Set.range b) := by
    rw [Submodule.ker_mkQ]
    exact Submodule.span_mono Set.subset_union_left
  have h := Submodule.comap_map_eq_self hker
  rw [hmap, Submodule.comap_top] at h
  exact ⟨b, h.symm⟩

/-- A regular local ring modulo elements `t₁,…,t_c ∈ 𝔪` whose classes in `𝔪/𝔪²` are linearly
independent over the residue field is regular (of dimension `dim R - c`), in particular a domain. -/
theorem regular_quotient_of_cotangent_indep {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {c : ℕ} (t : Fin c → R) (ht : ∀ i, t i ∈ maximalIdeal R)
    (hind : LinearIndependent (ResidueField R)
      (fun i => (maximalIdeal R).toCotangent ⟨t i, ht i⟩)) :
    (Ideal.span (Set.range t)).IsPrime ∧ IsRegularLocalRing (R ⧸ Ideal.span (Set.range t)) := by
  classical
  set a : Fin c → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨t i, ht i⟩ with ha
  have hcd : c ≤ Module.finrank (ResidueField R) (CotangentSpace R) := by
    simpa using hind.fintype_card_le_finrank
  obtain ⟨b, hb⟩ := bpAlg_exists_span_union_eq_top hind
  generalize he : Module.finrank (ResidueField R) (CotangentSpace R) - c = e at b hb
  let z : Fin e → maximalIdeal R := fun j =>
    Function.surjInv (maximalIdeal R).toCotangent_surjective (b j)
  let y : Fin (c + e) → maximalIdeal R := fun i =>
    if h : i.val < c then ⟨t ⟨i, h⟩, ht _⟩ else z ⟨i - c, by omega⟩
  have hy1 : ∀ j : Fin c, y (Fin.castAdd e j) = ⟨t j, ht j⟩ := by
    intro j; simp [y]
  have hy2 : ∀ j : Fin e, y (Fin.natAdd c j) = z j := by
    intro j; simp [y]
  have htop : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' Set.range y) = ⊤ := by
    rw [eq_top_iff, ← hb, Submodule.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨y (Fin.castAdd e j), ⟨_, rfl⟩, by rw [hy1]⟩
    · exact Submodule.subset_span ⟨y (Fin.natAdd c j), ⟨_, rfl⟩, by
        rw [hy2]; exact Function.surjInv_eq (maximalIdeal R).toCotangent_surjective _⟩
  have hspan : Submodule.span R (Set.range y) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp htop
  set xs : List R := List.ofFn (fun i => (y i : R)) with hxs
  have hlen : xs.length = (maximalIdeal R).spanFinrank := by
    rw [hxs, List.length_ofFn, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    omega
  have hgen : Ideal.ofList xs = maximalIdeal R := by
    have h1 : Submodule.map (maximalIdeal R).subtype (Submodule.span R (Set.range y))
        = maximalIdeal R := by
      rw [hspan, Submodule.map_top, Submodule.range_subtype]
    rw [← h1, Submodule.map_span, Ideal.ofList]
    congr 1
    ext x
    simp [hxs, List.mem_ofFn, Set.range]
  have htake : xs.take c = List.ofFn t := by
    apply List.ext_getElem
    · simp [hxs]
    · intro i h1 h2
      simp only [List.getElem_take, hxs, List.getElem_ofFn]
      have : i < c := by simpa using h2
      simp [y, this]
  have hcl : c ≤ xs.length := by rw [hlen, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]; exact hcd
  have hspanEq : Ideal.ofList (xs.take c) = Ideal.span (Set.range t) := by
    rw [htake, Ideal.ofList]; congr 1; ext x; simp [List.mem_ofFn, Set.range]
  obtain ⟨-, hreg⟩ := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).1 xs hgen hlen
  obtain ⟨hR, -⟩ := hreg c hcl
  rw [hspanEq] at hR
  refine ⟨?_, hR⟩
  have := IsRegularLocalRing.isDomain (R ⧸ Ideal.span (Set.range t))
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this


/-- Nakayama: if `a ∈ 𝔪` generates `𝔪` modulo `𝔪²` then `(a) = 𝔪`. -/
theorem span_eq_maximalIdeal_of_cotangent {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (a : R) (ha : a ∈ maximalIdeal R)
    (h : (maximalIdeal R).toCotangent ⟨a, ha⟩ ≠ 0)
    (hdim : Module.finrank (ResidueField R) (CotangentSpace R) = 1) :
    Ideal.span {a} = maximalIdeal R := by
  have hd : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' {(⟨a, ha⟩ : maximalIdeal R)}) = ⊤ := by
    rw [Set.image_singleton]
    refine (Submodule.eq_top_of_finrank_eq ?_)
    rw [finrank_span_singleton h, hdim]
  have := CotangentSpace.span_image_eq_top_iff.mp hd
  have h2 := congrArg (Submodule.map (maximalIdeal R).subtype) this
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_singleton] at h2
  rw [Ideal.submodule_span_eq] at h2
  simpa using h2


end KLOS.Link.Res.BP

end
