module

public import Mathlib.RingTheory.Artinian.Module

set_option maxSynthPendingDepth 3

/-!
# Units lift along surjections out of an Artinian (semilocal) ring
-/

@[expose] public noncomputable section

namespace KLOS.Link.UnitsLift

open Ideal in
theorem units_map_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsArtinianRing A] (φ : A →+* B) (hφ : Function.Surjective φ) :
    Function.Surjective (Units.map (φ : A →* B)) := by
  classical
  intro b
  obtain ⟨a, ha⟩ := hφ (b : B)
  obtain ⟨a', ha'⟩ := hφ (↑b⁻¹ : B)
  have hker : a * a' - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, ha, ha']; simp
  set I := RingHom.ker φ with hI
  have hfin := IsArtinianRing.setOf_isMaximal_finite A
  let S : Finset (Ideal A) := (Set.Finite.subset hfin
    (t := {m | m.IsMaximal ∧ a ∈ m}) (fun m hm => hm.1)).toFinset
  let T : Finset (Ideal A) := (Set.Finite.subset hfin
    (t := {m | m.IsMaximal ∧ a ∉ m}) (fun m hm => hm.1)).toFinset
  have hS : ∀ m, m ∈ S ↔ m.IsMaximal ∧ a ∈ m := by intro m; simp [S]
  have hT : ∀ m, m ∈ T ↔ m.IsMaximal ∧ a ∉ m := by intro m; simp [T]
  have hIm : ∀ m ∈ S, ¬ I ≤ m := by
    intro m hm hle
    rw [hS] at hm
    have h1 : a * a' - 1 ∈ m := hle hker
    have h2 : a * a' ∈ m := m.mul_mem_right _ hm.2
    exact hm.1.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.sub_mem h2 h1))
  set J : Ideal A := I ⊓ T.inf id with hJ
  have hJm : ∀ m ∈ S, ¬ J ≤ m := by
    intro m hm hle
    have hmax := ((hS m).1 hm).1
    have hprime : m.IsPrime := hmax.isPrime
    rcases hprime.inf_le.1 hle with h | h
    · exact hIm m hm h
    · obtain ⟨i, hi, hle'⟩ := (hprime.inf_le').1 h
      have hi' := (hT i).1 hi
      have := hi'.1.eq_of_le hmax.ne_top hle'
      exact hi'.2 (this ▸ ((hS m).1 hm).2)
  have hnot : ¬ ((J : Set A) ⊆ ⋃ i ∈ (S : Set (Ideal A)), ((id i : Ideal A) : Set A)) := by
    rw [Ideal.subset_union_prime (s := S) (f := id) ⊥ ⊥ (fun i hi _ _ =>
      ((hS i).1 hi).1.isPrime)]
    rintro ⟨i, hi, hle⟩
    exact hJm i hi hle
  rw [Set.not_subset] at hnot
  obtain ⟨x, hxJ, hx⟩ := hnot
  simp only [Set.mem_iUnion, SetLike.mem_coe, id, not_exists, exists_prop, Finset.mem_coe] at hx
  have hxI : x ∈ I := hxJ.1
  have hu : IsUnit (a + x) := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a + x})
      (by simpa [Ideal.span_singleton_eq_top] using h)
    have hmem : a + x ∈ m := hle (Ideal.mem_span_singleton_self _)
    by_cases ham : a ∈ m
    · exact hx m ⟨(hS m).2 ⟨hm, ham⟩, by simpa using m.sub_mem hmem ham⟩
    · have hxm : x ∈ m := by
        have : T.inf id ≤ m := Finset.inf_le ((hT m).2 ⟨hm, ham⟩)
        exact this hxJ.2
      exact ham (by simpa using m.sub_mem hmem hxm)
  refine ⟨hu.unit, ?_⟩
  ext
  simp [ha, (RingHom.mem_ker.1 hxI)]

end KLOS.Link.UnitsLift

end
