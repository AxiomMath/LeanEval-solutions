module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DimFieldFormula

set_option maxSynthPendingDepth 3

/-!
# Leaf D: `dim T_Q = dim T_ζ + dim (T/ζ)_Q` on a dense open of `V(ζ)`

Proof: for each minimal prime `ζ''` of `T` not contained in `ζ` pick `g''∈ ζ''∖ζ` and let `g` be their product; for `Q ⊇ ζ`, `g ∉ Q`, the minimal primes of `T` inside `Q` are those inside `ζ`, so `dim T_Q = max_{ζ' ⊆ ζ} ht(Q/ζ')` and `ht(Q/ζ') = ht(ζ/ζ') + ht(Q/ζ)` in the affine domain `T/ζ'` (`ht P + dim (T/ζ'/P) = dim T/ζ'`; see StacksDraft `Variety/Defs/Dimension/*`, `Catenary`).
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

theorem exists_elt_not_mem_mem_finset {T : Type*} [CommRing T] (ζ : Ideal T) [ζ.IsPrime]
    (S : Finset (Ideal T)) (h : ∀ m ∈ S, ¬ m ≤ ζ) : ∃ g : T, g ∉ ζ ∧ ∀ m ∈ S, g ∈ m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
  | insert m0 S hm0 ih =>
    obtain ⟨g, hg, hgS⟩ := ih fun m hm => h m (Finset.mem_insert_of_mem hm)
    obtain ⟨x, hx0, hxζ⟩ := Set.not_subset.1 (h m0 (Finset.mem_insert_self _ _))
    refine ⟨g * x, fun hmem => ?_, ?_⟩
    · rcases (Ideal.IsPrime.mem_or_mem ‹ζ.IsPrime› hmem) with h1 | h1
      · exact hg h1
      · exact hxζ h1
    · intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact Ideal.mul_mem_left _ _ hx0
      · exact Ideal.mul_mem_right _ _ (hgS m hm)

theorem enat_le_of_forall_natCast_le {x y : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ x → (n : ℕ∞) ≤ y) :
    x ≤ y := by
  induction x using ENat.recTopCoe with
  | top =>
    refine top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun n => h n ?_)
    exact le_top
  | coe n => exact h n le_rfl

theorem exists_dim_generization {k T : Type*} [Field k] [CommRing T] [Algebra k T]
    [Algebra.FiniteType k T] (ζ : Ideal T) [ζ.IsPrime] :
    ∃ g : T, g ∉ ζ ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q), g ∉ Q →
      ringKrullDim (Localization.AtPrime Q) =
        ringKrullDim (Localization.AtPrime ζ) + ringKrullDim (locQuot ζ Q hζ) := by
  classical
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  obtain ⟨g, hgζ, hg⟩ := exists_elt_not_mem_mem_finset ζ
    ((minimalPrimes.finite_of_isNoetherianRing T).toFinset.filter (fun m => ¬ m ≤ ζ))
    (fun m hm => (Finset.mem_filter.1 hm).2)
  refine ⟨g, hgζ, fun Q _ hζ hgQ => ?_⟩
  haveI : (Q.map (Ideal.Quotient.mk ζ)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hζ
  have key : Q.height = ζ.height + (Q.map (Ideal.Quotient.mk ζ)).height := by
    refine le_antisymm ?_ ?_
    · refine enat_le_of_forall_natCast_le fun n hn => ?_
      obtain ⟨m, hm, hmQ, hn'⟩ := Ideal.exists_mem_minimalPrimes_le_height_map Q hn
      haveI : m.IsPrime := Ideal.minimalPrimes_isPrime hm
      have hmζ : m ≤ ζ := by
        by_contra hcon
        exact hgQ (hmQ (hg m (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hm, hcon⟩)))
      rw [height_map_eq_add_height_map_field k m ζ Q hmζ hζ] at hn'
      refine hn'.trans ?_
      exact add_le_add (le_trans le_self_add (height_map_quotient_add_height_le m ζ hmζ)) le_rfl
    · rw [add_comm]; exact height_map_quotient_add_height_le ζ Q hζ
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    IsLocalization.AtPrime.ringKrullDim_eq_height ζ (Localization.AtPrime ζ),
    IsLocalization.AtPrime.ringKrullDim_eq_height (Q.map (Ideal.Quotient.mk ζ)) (locQuot ζ Q hζ),
    key]
  push_cast
  rfl

end KLOS.Bertini.SmoothCI.S2

end
