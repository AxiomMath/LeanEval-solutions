module

public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Pure algebra behind `zSide_group` (book 8.3.7 (3) / 8.7.7.1)

Abstract setting: a commutative group `G` (the units `Γ(T, 𝒪)ˣ`), a subgroup `U` (image of
`Γ(Z, 𝒪)ˣ`), a set `Pr` of "pairs of sections" closed under a product and a swap, a ratio
`u : Pr → G` which is multiplicative and inverted by swap, and an additive "order vector difference"
`δ : Pr → (J → ℤ)` (`J` finite) such that `δ p = 0` forces `u p ∈ U`.  Then all the ratios lie
in `U ⊔ Γz` for a finitely generated subgroup `Γz`.
-/

@[expose] public noncomputable section

namespace KLOS.Link.LP.ZG

theorem exists_fg_of_additive {Pr G J : Type*} [CommGroup G] [Finite J] (U : Subgroup G)
    (mul : Pr → Pr → Pr) (swap : Pr → Pr) (u : Pr → G) (δ : Pr → J → ℤ)
    (hu_mul : ∀ p q, u (mul p q) = u p * u q) (hu_swap : ∀ p, u (swap p) = (u p)⁻¹)
    (hδ_mul : ∀ p q, δ (mul p q) = δ p + δ q) (hδ_swap : ∀ p, δ (swap p) = -δ p)
    (hker : ∀ p, δ p = 0 → u p ∈ U) :
    ∃ Γz : Subgroup G, Γz.FG ∧ ∀ p, u p ∈ U ⊔ Γz := by
  classical
  rcases isEmpty_or_nonempty Pr with hE | ⟨⟨p₀⟩⟩
  · exact ⟨⊥, Subgroup.FG.bot, fun p => (hE.false p).elim⟩
  haveI : Nonempty Pr := ⟨p₀⟩
  let X : Set (J → ℤ) := Set.range δ
  have hfg : (Submodule.span ℤ X).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFX, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).1 hfg
  have hex : ∀ d ∈ F, ∃ q, δ q = d := fun d hd => hFX hd
  choose! f hf using hex
  let Γz : Subgroup G := Subgroup.closure (u '' (f '' (F : Set (J → ℤ))))
  have hΓfg : Γz.FG := Subgroup.isMulFG_iff.2 ⟨(F.image (fun d => u (f d))), by
    simp only [Finset.coe_image, Γz, Set.image_image]⟩
  refine ⟨Γz, hΓfg, fun p => ?_⟩
  have hmem : δ p ∈ Submodule.span ℤ (F : Set (J → ℤ)) := by
    rw [← hF]; exact Submodule.subset_span ⟨p, rfl⟩
  have hcl : δ p ∈ AddSubgroup.closure (F : Set (J → ℤ)) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    exact hmem
  have key : ∀ d ∈ AddSubgroup.closure (F : Set (J → ℤ)), ∃ q, δ q = d ∧ u q ∈ Γz := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      exact ⟨f d, hf d hd, Subgroup.subset_closure ⟨f d, ⟨d, hd, rfl⟩, rfl⟩⟩
    | zero =>
      refine ⟨mul p₀ (swap p₀), ?_, ?_⟩
      · rw [hδ_mul, hδ_swap, add_neg_cancel]
      · rw [hu_mul, hu_swap, mul_inv_cancel]; exact Γz.one_mem
    | add d d' _ _ ih ih' =>
      obtain ⟨q, hq, hqu⟩ := ih
      obtain ⟨q', hq', hqu'⟩ := ih'
      exact ⟨mul q q', by rw [hδ_mul, hq, hq'], by rw [hu_mul]; exact Γz.mul_mem hqu hqu'⟩
    | neg d _ ih =>
      obtain ⟨q, hq, hqu⟩ := ih
      exact ⟨swap q, by rw [hδ_swap, hq], by rw [hu_swap]; exact Γz.inv_mem hqu⟩
  obtain ⟨q, hq, hqu⟩ := key _ hcl
  have h0 : δ (mul p (swap q)) = 0 := by rw [hδ_mul, hδ_swap, hq, add_neg_cancel]
  have h1 := hker _ h0
  rw [hu_mul, hu_swap] at h1
  have : u p = (u p * (u q)⁻¹) * u q := by rw [inv_mul_cancel_right]
  rw [this]
  exact Subgroup.mul_mem_sup h1 hqu

end KLOS.Link.LP.ZG

end
