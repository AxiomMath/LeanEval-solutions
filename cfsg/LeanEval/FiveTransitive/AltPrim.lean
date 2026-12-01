module

public import LeanEval.FiveTransitive.AltBlocks

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction Set
open scoped Pointwise

variable {m : ℕ}

/-- A subgroup with `AltDC` fixes a point or acts preprimitively. -/
theorem AltDC.fixed_or_preprimitive (hm : 12 ≤ m) {K : Subgroup (Perm (Fin m))}
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K) :
    (∃ p : Fin m, ∀ k ∈ K, k p = p) ∨ IsPreprimitive K (Fin m) := by
  classical
  by_cases hfp : ∃ p : Fin m, ∀ k ∈ K, k p = p
  · exact Or.inl hfp
  right
  push Not at hfp
  have hpre : IsPretransitive K (Fin m) := by
    refine ⟨fun p q => ?_⟩
    by_contra hcon
    push Not at hcon
    set s : Set (Fin m) := {x | ∃ k ∈ K, k p = x} with hs
    have hsmem : ∀ x, x ∈ s ↔ ∃ k ∈ K, k p = x := fun x => Iff.rfl
    have hqs : q ∉ s := by
      rintro ⟨k, hk, e⟩
      exact hcon ⟨k, hk⟩ e
    have hps : p ∈ s := ⟨1, K.one_mem, rfl⟩
    have hcl : ∀ k ∈ K, ∀ x ∈ s, k x ∈ s := by
      rintro k hk x ⟨k', hk', rfl⟩
      exact ⟨k * k', K.mul_mem hk hk', rfl⟩
    have hcl' : ∀ k ∈ K, ∀ x, x ∉ s → k x ∉ s := by
      intro k hk x hx hkx
      apply hx
      have := hcl k⁻¹ (K.inv_mem hk) _ hkx
      simpa using this
    have hinv : ∀ k ∈ K, k • s = s := by
      intro k hk
      refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_smul_set]) (Set.toFinite _)
      rintro _ ⟨x, hx, rfl⟩
      exact hcl k hk x hx
    obtain ⟨k0, hk0, hne⟩ := hfp p
    have h2 : 2 ≤ s.ncard := by
      have := (Set.one_lt_ncard_iff (Set.toFinite s)).mpr
        ⟨k0 p, p, hcl k0 hk0 p hps, hps, hne⟩
      omega
    obtain ⟨q', hq's, hq'q⟩ : ∃ q', q' ∉ s ∧ q' ≠ q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k1, hk1, hne1⟩ := hfp q
      exact hne1 (hcon _ (hcl' k1 hk1 q hqs))
    have hc : s.ncard + sᶜ.ncard = m := by
      have := Set.ncard_add_ncard_compl s
      simpa using this
    have h2c : 2 ≤ sᶜ.ncard := by
      have := (Set.one_lt_ncard_iff (Set.toFinite sᶜ)).mpr ⟨q, q', hqs, hq's, hq'q.symm⟩
      omega
    exact AltDC.twoPart hm hKA hDC s h2 (by omega) (fun g hg => Or.inl (hinv g hg))
  have : IsPreprimitive K (Fin m) := by
    refine ⟨fun {B} hB => ?_⟩
    by_contra hcon
    unfold IsTrivialBlock at hcon
    push Not at hcon
    exact AltDC.blocks hm hKA hDC B hB hcon.1 hcon.2
  exact this

end CFSG.Applications.LeanEval.FiveTransitive
