module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Defs

/-!
# O'Nan–Scott-lite: a primitive maximal subgroup is the normaliser of each normal subgroup
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv

/-- Every non-trivial finite subgroup has a minimal normal subgroup. -/
theorem exists_isMinNormalIn {G : Type*} [Group G] [Finite G] {M : Subgroup G} (hM : M ≠ ⊥) :
    ∃ N : Subgroup G, IsMinNormalIn N M := by
  classical
  obtain ⟨N, hNS, hmin⟩ := wellFounded_lt.has_min
    {K : Subgroup G | K ≤ M ∧ K ≠ ⊥ ∧ (K.subgroupOf M).Normal}
    ⟨M, le_rfl, hM, by simpa using (inferInstance : (⊤ : Subgroup M).Normal)⟩
  refine ⟨N, hNS.1, hNS.2.1, hNS.2.2, fun K hK hK0 hKn => ?_⟩
  by_contra hne
  exact hmin K ⟨hK.trans hNS.1, hK0, hKn⟩ (lt_of_le_of_ne hK hne)

/-- An element of `Perm (Fin n)` (`n ≥ 4`) commuting with all of `Alt n` is trivial. -/
theorem eq_one_of_commute_alt {n : ℕ} (hn : 4 ≤ n) (g : Perm (Fin n))
    (h : ∀ a ∈ alternatingGroup (Fin n), a * g = g * a) : g = 1 := by
  classical
  refine Equiv.ext fun x => ?_
  by_contra hx
  have hx' : g x ≠ x := hx
  have hcard : 2 ≤ (Finset.univ \ {x, g x} : Finset (Fin n)).card := by
    have h1 : ({x, g x} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, g x} : Finset (Fin n)))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hy hz
  have hmem : swap x y * swap y z ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (Ne.symm hy.1),
      Equiv.Perm.sign_swap hyz]; decide
  have key : (swap x y * swap y z) (g x) = g ((swap x y * swap y z) x) :=
    congrArg (· x) (h _ hmem)
  have hcx : (swap x y * swap y z) x = y := by
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hy.1) (Ne.symm hz.1), Equiv.swap_apply_left]
  have hgx : (swap x y * swap y z) (g x) = g x := by
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hy.2) (Ne.symm hz.2),
      Equiv.swap_apply_of_ne_of_ne hx' (Ne.symm hy.2)]
  rw [hgx, hcx] at key
  exact hy.1 (g.injective key).symm

/-- **L1.**  `n ≥ 5`, `Alt n ≤ H`, `M ∈ PrimMax n H` and `1 ≠ N ⊴ M`.  Then `M = H ⊓ N_{Sym}(N)`.
Proof: `M ≤ H ⊓ N(N) ≤ H`; by maximality equality holds or `N ⊴ H`.  In the latter case
`N ⊓ Alt n ⊴ Alt n` (simple for `n ≥ 5`), so either `Alt n ≤ N ≤ M` (excluded) or
`N ⊓ Alt n = ⊥`, so `|N| ≤ 2` and `N` is central in `H` (a normal subgroup of order `≤ 2`),
but the centraliser of `Alt n` in `Perm (Fin n)` is trivial for `n ≥ 4`. -/
theorem eq_inf_normalizer {n : ℕ} (hn : 5 ≤ n) {H M N : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) (hM : M ∈ PrimMax n H) (hNM : N ≤ M) (hN : N ≠ ⊥)
    (hNn : (N.subgroupOf M).Normal) : M = H ⊓ Subgroup.normalizer (N : Set (Perm (Fin n))) := by
  have hMX : M ≤ H ⊓ Subgroup.normalizer (N : Set (Perm (Fin n))) :=
    le_inf hM.1.1 ((Subgroup.normal_subgroupOf_iff_le_normalizer hNM).1 hNn)
  have hle : M.subgroupOf H ≤ (H ⊓ Subgroup.normalizer (N : Set (Perm (Fin n)))).subgroupOf H :=
    fun x hx => hMX hx
  rcases hM.1.2.le_iff.1 hle with h | h
  · -- `H` normalises `N`
    exfalso
    have hHN : H ≤ Subgroup.normalizer (N : Set (Perm (Fin n))) := by
      have : H ≤ H ⊓ Subgroup.normalizer (N : Set (Perm (Fin n))) :=
        Subgroup.subgroupOf_eq_top.1 h
      exact this.trans inf_le_right
    have hAN : alternatingGroup (Fin n) ≤ Subgroup.normalizer (N : Set (Perm (Fin n))) :=
      hAH.trans hHN
    haveI : IsSimpleGroup (alternatingGroup (Fin n)) :=
      alternatingGroup.isSimpleGroup (by simpa using hn)
    haveI : (N.subgroupOf (alternatingGroup (Fin n))).Normal := by
      refine ⟨fun x hx g => ?_⟩
      have hg := Subgroup.mem_normalizer_iff.1 (hAN g.2) x
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      exact (hg.1 hx)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf (alternatingGroup (Fin n))) with h0 | h1
    · have hd := Subgroup.subgroupOf_eq_bot.1 h0
      refine hN (eq_bot_iff.2 fun g hg => ?_)
      rw [Subgroup.mem_bot]
      refine eq_one_of_commute_alt (by omega) g fun a ha => ?_
      have h1 : a * g * a⁻¹ * g⁻¹ ∈ N :=
        N.mul_mem ((Subgroup.mem_normalizer_iff.1 (hAN ha) g).1 hg) (N.inv_mem hg)
      have h2 : a * g * a⁻¹ * g⁻¹ ∈ alternatingGroup (Fin n) := by
        rw [mul_assoc, mul_assoc]
        exact mul_mem ha (by
          have := (alternatingGroup (Fin n)).inv_mem ha
          simpa [mul_assoc] using (inferInstance : (alternatingGroup (Fin n)).Normal).conj_mem _
            this g)
      have := Subgroup.disjoint_def.1 hd h1 h2
      calc a * g = a * g * a⁻¹ * g⁻¹ * (g * a) := by group
        _ = g * a := by rw [this, one_mul]
    · exact hM.2.2 ((Subgroup.subgroupOf_eq_top.1 h1).trans hNM)
  · have := (Subgroup.subgroupOf_inj).1 h.symm
    rw [inf_eq_left.2 hM.1.1, inf_eq_left.2 (inf_le_left)] at this
    exact this

end NikolovSegal.MS.ONS
