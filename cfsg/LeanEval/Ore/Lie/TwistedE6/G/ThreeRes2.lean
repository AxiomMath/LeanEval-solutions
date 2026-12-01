module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeRes1

/-!
# ²E₆(3), node 1: resolving a bad big-cell state (part 2: the node-0 pivot)

If `κ = chiHom (nd 3) ρ = 1`, a flip at relative node 0 (`λ = -1`) changes `κ` to `-1` without
changing the bit `ρ (nd 3)`, and `resolve_alpha` finishes.  If both node-0 coordinates vanish, a
conjugation by `xx_0(1)` creates one (the bad torus part acts by `-1` on `X_{α₂}`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
theorem resolve_c0 {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (ht : t ∈ ⨆ i, hHat k θ i) (h3 : ρ (nd 3) = -1) (hκ : chiHom (nd 3) ρ = 1)
    (hV : V ∈ Neg (θ := θ)) (hu : u ∈ Pos (θ := θ)) {c : Apar θ ⟨3, by decide⟩} (hc : c ≠ 0)
    {n : fixedGroup k θ} (hn : n ∈ NegRad (θ := θ) ⟨3, by decide⟩)
    (hVe : V = yy hθ ⟨3, by decide⟩ c * n) : GoodCell θ (V * t * u) := by
  obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_neg_m1 hθ ⟨3, by decide⟩ hV ht hu hc hn hVe
  have ht' : tt hθ ⟨3, by decide⟩ (-1) * t ∈ ⨆ i, hHat k θ i :=
    mul_mem (Subgroup.mem_iSup_of_mem _ (A.tt_mem_hHat hθ ⟨3, by decide⟩ _)) ht
  have h' := rep_mul_left h (a := nd 1) rfl (map_fixed_unit (-1)) (tt_val_nd1 hθ (-1))
  refine GoodCell.of_conj (xx hθ ⟨3, by decide⟩ s) hfl ?_
  refine resolve_alpha hθ h' ht' ?_ ?_ hV' hu'
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (by decide), one_mul, h3]
  · rw [map_mul, chiHom_nd3_single_nd1, map_neg_one_unit, hκ, mul_one]

include hθ in
theorem resolve_b0 {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (ht : t ∈ ⨆ i, hHat k θ i) (h3 : ρ (nd 3) = -1) (hκ : chiHom (nd 3) ρ = 1)
    (hV : V ∈ Neg (θ := θ)) {q : fixedGroup k θ} (hq : q ∈ Rad (θ := θ) ⟨3, by decide⟩)
    {b : Apar θ ⟨3, by decide⟩} (hb : b ≠ 0) (hue : u = q * xx hθ ⟨3, by decide⟩ b) :
    GoodCell θ (V * t * u) := by
  obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_pos_m1 hθ ⟨3, by decide⟩ hV ht hq hb hue
  have ht' : t * tt hθ ⟨3, by decide⟩ (-1) ∈ ⨆ i, hHat k θ i :=
    mul_mem ht (Subgroup.mem_iSup_of_mem _ (A.tt_mem_hHat hθ ⟨3, by decide⟩ _))
  have h' := rep_mul_right h (a := nd 1) rfl (map_fixed_unit (-1)) (tt_val_nd1 hθ (-1))
  refine GoodCell.of_conj (yy hθ ⟨3, by decide⟩ s) hfl ?_
  refine resolve_alpha hθ h' ht' ?_ ?_ hV' hu'
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (by decide), mul_one, h3]
  · rw [map_mul, chiHom_nd3_single_nd1, map_neg_one_unit, hκ, one_mul]

theorem a3_neg_one : a3 (-1 : Apar θ ⟨3, by decide⟩) = -1 := rfl

theorem a3_one : a3 (1 : Apar θ ⟨3, by decide⟩) = 1 := rfl

theorem a3_injective {x y : Apar θ ⟨3, by decide⟩} (h : a3 x = a3 y) : x = y :=
  Subtype.ext h

theorem a3_two_ne (hne : (-1 : kˣ) ≠ 1) : a3 ((-1 : Apar θ ⟨3, by decide⟩) + -1) ≠ 0 := by
  intro h
  apply hne
  apply Units.ext
  have : (-1 : k) + -1 = 0 := h
  push_cast
  linear_combination this

include hθ in
/-- the bad torus part acts by `-1` on `X_{α₂}` -/
theorem xi0 (hk : Nat.card (fixedFieldE6 θ) = 3) {t : fixedGroup k θ}
    {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ) (h3 : ρ (nd 3) = -1) :
    chi_3t (Pi.single (nd 1) 1) ρ = -1 := by
  have h1 : Units.map (θ : k →* k) (ρ (nd 1)) = ρ (nd 1) := (h.1 (nd 1)).symm
  rw [chi_single_nd1, h3]
  rcases fixedUnit_pm_one hk _ h1 with h' | h' <;> rw [h'] <;> norm_num

include hθ in
theorem resolve_00 (hk : Nat.card (fixedFieldE6 θ) = 3) (hne : (-1 : kˣ) ≠ 1)
    {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (ht : t ∈ ⨆ i, hHat k θ i) (h3 : ρ (nd 3) = -1) (hκ : chiHom (nd 3) ρ = 1)
    (hV : V ∈ NegRad (θ := θ) ⟨3, by decide⟩) (hu : u ∈ Rad (θ := θ) ⟨3, by decide⟩) :
    GoodCell θ (V * t * u) := by
  set x := xx hθ ⟨3, by decide⟩ 1 with hx
  have hxL : x ∈ Levi hθ ⟨3, by decide⟩ := xx_mem_levi hθ _ _
  have hxinv : x⁻¹ = xx hθ ⟨3, by decide⟩ (-1) := by
    rw [hx, inv_eq_iff_mul_eq_one, ← xx_add, add_neg_cancel, xx_zero]
  have hxL' : xx hθ ⟨3, by decide⟩ (-1) ∈ Levi hθ ⟨3, by decide⟩ := xx_mem_levi hθ _ _
  -- the torus part conjugates `xx(-1)` to `xx(1)`
  obtain ⟨c', hc', hv'⟩ := conj_xx0 hθ h ht (-1)
  have hc1 : c' = 1 := by
    apply a3_injective
    rw [hv', xi0 hθ hk h h3, a3_one]
    simp [a3_neg_one]
  rw [hc1] at hc'
  have hconj : t⁻¹ * x * t = xx hθ ⟨3, by decide⟩ (-1) := by
    have : t * xx hθ ⟨3, by decide⟩ (-1) * t⁻¹ = x := hc'
    rw [← this]; group
  have hV1 : x * V * x⁻¹ ∈ NegRad (θ := θ) ⟨3, by decide⟩ := A.conj_negrad hθ _ hxL hV
  have hq' : xx hθ ⟨3, by decide⟩ (-1) * u * x ∈ Rad (θ := θ) ⟨3, by decide⟩ := by
    have := A.conj_rad hθ ⟨3, by decide⟩ hxL' hu
    have e : (xx hθ ⟨3, by decide⟩ (-1))⁻¹ = x := by rw [← hxinv, inv_inv]
    rwa [e] at this
  have hstate : x * (V * t * u) * x⁻¹ =
      (x * V * x⁻¹) * t * ((xx hθ ⟨3, by decide⟩ (-1) * u * x) *
        xx hθ ⟨3, by decide⟩ ((-1) + -1)) := by
    have e : xx hθ ⟨3, by decide⟩ ((-1) + -1) = xx hθ ⟨3, by decide⟩ (-1) * xx hθ ⟨3, by decide⟩ (-1) :=
      xx_add hθ _ _ _
    rw [e]
    have hxt : x * t = t * xx hθ ⟨3, by decide⟩ (-1) := by rw [← hconj]; group
    calc x * (V * t * u) * x⁻¹ = (x * V * x⁻¹) * (x * t) * u * x⁻¹ := by group
      _ = (x * V * x⁻¹) * (t * xx hθ ⟨3, by decide⟩ (-1)) * u * x⁻¹ := by rw [hxt]
      _ = _ := by rw [← hxinv]; group
  refine GoodCell.of_conj x hstate ?_
  exact resolve_b0 hθ h ht h3 hκ (A.negrad_le_neg _ hV1) hq' (a3_two_ne hne |> fun hh h0 => hh (by rw [h0]; rfl)) rfl

end CFSG.LeanEval.Ore.TwistedE6Core
