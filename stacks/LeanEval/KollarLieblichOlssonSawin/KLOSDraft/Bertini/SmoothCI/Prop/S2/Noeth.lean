module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Leaf L1 (topological): a set of primes of `T` avoided over the generic point of `D` lies over a proper closed set

Let `T` be a Noetherian `D`-algebra, `D` a domain.  Suppose `S ⊆ Spec T` is such that for every prime
`ζ` of `T` with `ζ ∩ D = 0` there is `g ∉ ζ` with `S ∩ V(ζ) ∩ D(g) = ∅`.  Then there is `0 ≠ d ∈ D`
lying in `Q ∩ D` for every `Q ∈ S`.

Proof: `closure S` has finitely many irreducible components `V(ζ_i)` and `S ∩ V(ζ_i)` is dense in
`V(ζ_i)`.  If `ζ_i ∩ D = 0` then `D(g_i) ∩ V(ζ_i)` is a nonempty open of `V(ζ_i)` so it meets `S`,
contradiction.  So each `ζ_i ∩ D ≠ 0`; pick `0 ≠ d_i ∈ ζ_i ∩ D` and put `d = ∏ d_i`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

theorem exists_ne_zero_mem_of_avoid_generic {D T : Type*} [CommRing D] [IsDomain D] [CommRing T]
    [IsNoetherianRing T] [Algebra D T] (S : Set (PrimeSpectrum T))
    (h : ∀ ζ : PrimeSpectrum T, ζ.asIdeal.comap (algebraMap D T) = ⊥ →
      ∃ g : T, g ∉ ζ.asIdeal ∧ ∀ Q ∈ S, ζ ≤ Q → g ∉ Q.asIdeal → False) :
    ∃ d : D, d ≠ 0 ∧ ∀ Q ∈ S, algebraMap D T d ∈ Q.asIdeal := by
  classical
  haveI : TopologicalSpace.NoetherianSpace (PrimeSpectrum T) := inferInstance
  have key : ∀ Z : TopologicalSpace.Closeds (PrimeSpectrum T), ∀ S : Set (PrimeSpectrum T),
      (S ⊆ Z) →
      (∀ ζ : PrimeSpectrum T, ζ.asIdeal.comap (algebraMap D T) = ⊥ →
        ∃ g : T, g ∉ ζ.asIdeal ∧ ∀ Q ∈ S, ζ ≤ Q → g ∉ Q.asIdeal → False) →
      ∃ d : D, d ≠ 0 ∧ ∀ Q ∈ S, algebraMap D T d ∈ Q.asIdeal := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | _ Z ih =>
    intro S hSZ hS
    by_cases hemp : S = ∅
    · exact ⟨1, one_ne_zero, by simp [hemp]⟩
    have hclZ : closure S ⊆ (Z : Set _) := Z.isClosed.closure_subset_iff.mpr hSZ
    by_cases hlt : (⟨closure S, isClosed_closure⟩ : TopologicalSpace.Closeds _) < Z
    · exact ih _ hlt S subset_closure hS
    have hZeq : (Z : Set (PrimeSpectrum T)) = closure S := by
      refine le_antisymm ?_ hclZ
      by_contra hn
      exact hlt (lt_of_le_of_ne hclZ (fun e => hn (e ▸ le_rfl)))
    by_cases hirr : IsPreirreducible (Z : Set (PrimeSpectrum T))
    · -- irreducible case
      have hne : (S).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have hirr' : IsIrreducible (Z : Set (PrimeSpectrum T)) :=
        ⟨hZeq ▸ hne.closure, hirr⟩
      set ζ : PrimeSpectrum T := hirr'.genericPoint
      have hcl : closure ({ζ} : Set _) = Z := hirr'.closure_genericPoint Z.isClosed
      by_cases hz : ζ.asIdeal.comap (algebraMap D T) = ⊥
      · exfalso
        obtain ⟨g, hg, hg2⟩ := hS ζ hz
        have hζ : ζ ∈ closure S := by
          rw [← hZeq, ← hcl]; exact subset_closure rfl
        obtain ⟨Q, hQ1, hQ2⟩ := mem_closure_iff.mp hζ (PrimeSpectrum.basicOpen g : Set _)
          (PrimeSpectrum.basicOpen g).isOpen hg
        refine hg2 Q hQ2 ?_ hQ1
        rw [PrimeSpectrum.le_iff_mem_closure, hcl]
        exact hSZ hQ2
      · obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).mp hz
        refine ⟨d, hd0, fun Q hQ => ?_⟩
        have : ζ ≤ Q := by
          rw [PrimeSpectrum.le_iff_mem_closure, hcl]
          exact hSZ hQ
        exact this hd
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      push_neg at hirr
      obtain ⟨z1, z2, h1, h2, hsub, hn1, hn2⟩ := hirr
      let Z1 : TopologicalSpace.Closeds (PrimeSpectrum T) := ⟨(Z : Set _) ∩ z1, Z.isClosed.inter h1⟩
      let Z2 : TopologicalSpace.Closeds (PrimeSpectrum T) := ⟨(Z : Set _) ∩ z2, Z.isClosed.inter h2⟩
      have hZ1 : Z1 < Z := lt_of_le_of_ne Set.inter_subset_left (fun e => hn1 (by
        intro x hx; have : x ∈ Z1 := e ▸ hx; exact this.2))
      have hZ2 : Z2 < Z := lt_of_le_of_ne Set.inter_subset_left (fun e => hn2 (by
        intro x hx; have : x ∈ Z2 := e ▸ hx; exact this.2))
      obtain ⟨d1, hd1, hd1'⟩ := ih Z1 hZ1 (S ∩ Z1) (fun x hx => hx.2)
        (fun ζ hζ => by
          obtain ⟨g, hg, hg2⟩ := hS ζ hζ
          exact ⟨g, hg, fun Q hQ => hg2 Q hQ.1⟩)
      obtain ⟨d2, hd2, hd2'⟩ := ih Z2 hZ2 (S ∩ Z2) (fun x hx => hx.2)
        (fun ζ hζ => by
          obtain ⟨g, hg, hg2⟩ := hS ζ hζ
          exact ⟨g, hg, fun Q hQ => hg2 Q hQ.1⟩)
      refine ⟨d1 * d2, mul_ne_zero hd1 hd2, fun Q hQ => ?_⟩
      rcases hsub (hSZ hQ) with hq | hq
      · rw [map_mul]
        exact Ideal.mul_mem_right _ _ (hd1' Q ⟨hQ, hSZ hQ, hq⟩)
      · rw [map_mul]
        exact Ideal.mul_mem_left _ _ (hd2' Q ⟨hQ, hSZ hQ, hq⟩)
  exact key ⟨closure S, isClosed_closure⟩ S subset_closure h

end KLOS.Bertini.SmoothCI.S2

end
