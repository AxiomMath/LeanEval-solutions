module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeAct
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeGauss1

/-!
# ²E₆(3), node 1: resolving a bad big-cell state (part 1)

`GoodCell x`: `x` has a big-cell conjugate with torus part in `G1N (nf 1)`.  Here: the node-1 Weyl
step and the exact flips with `λ = -1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- `x` has a big-cell conjugate whose torus part lies in `G1N (nf 1)` -/
@[expose] def GoodCell (θ : k →+* k) (x : fixedGroup k θ) : Prop :=
  ∃ kk V t u : fixedGroup k θ, kk * x * kk⁻¹ = V * t * u ∧ V ∈ Neg (θ := θ) ∧
    t ∈ G1N k θ (nf 1) ∧ u ∈ Pos (θ := θ)

theorem GoodCell.of_conj {x y : fixedGroup k θ} (m : fixedGroup k θ) (h : m * x * m⁻¹ = y)
    (hy : GoodCell θ y) : GoodCell θ x := by
  obtain ⟨kk, V, t, u, he, hV, ht, hu⟩ := hy
  refine ⟨kk * m, V, t, u, ?_, hV, ht, hu⟩
  rw [← he, ← h]; group

include hθ in
theorem nHat_conj_negrad (j) {V : fixedGroup k θ} (hV : V ∈ NegRad (θ := θ) j) :
    nHat θ (fnode j) * V * (nHat θ (fnode j))⁻¹ ∈ NegRad (θ := θ) j := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  rw [A.negrad_eq] at hV ⊢
  exact CFSG.LieType.SpecialLinear.conj_n_mem_negUnipotentExcept hct (fnode j) hV

include hθ in
theorem nHat_conj_rad (j) {u : fixedGroup k θ} (hu : u ∈ Rad (θ := θ) j) :
    nHat θ (fnode j) * u * (nHat θ (fnode j))⁻¹ ∈ Rad (θ := θ) j := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  rw [A.rad_eq] at hu ⊢
  exact conj_n_mem_posUnipotentExcept hct (fnode j) hu

include hθ in
/-- **Node-1 Weyl step.** `V ∈ NegRad_α`, `u ∈ Rad_α`, bad representative with `κ = -1`. -/
theorem good_of_weyl {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (h3 : ρ (nd 3) = -1) (hκ : chiHom (nd 3) ρ = -1)
    (hV : V ∈ NegRad (θ := θ) ⟨2, by decide⟩) (hu : u ∈ Rad (θ := θ) ⟨2, by decide⟩) :
    GoodCell θ (V * t * u) := by
  refine ⟨nHat θ (nf 1), nHat θ (nf 1) * V * (nHat θ (nf 1))⁻¹,
    nHat θ (nf 1) * t * (nHat θ (nf 1))⁻¹, nHat θ (nf 1) * u * (nHat θ (nf 1))⁻¹, by group,
    A.negrad_le_neg _ (nHat_conj_negrad hθ ⟨2, by decide⟩ hV), ?_,
    A.rad_le_pos _ (nHat_conj_rad hθ ⟨2, by decide⟩ hu)⟩
  refine mem_G1N_of_rep hθ (rep_nHat h) ?_
  simp [Pi.mul_apply, h3, hκ]

/-- flip with `λ = -1` along the `X_{-α_j}`-coordinate -/
theorem flip_neg_m1 (j) {V t u : fixedGroup k θ} (hV : V ∈ Neg (θ := θ))
    (ht : t ∈ ⨆ i, hHat k θ i) (hu : u ∈ Pos (θ := θ)) {c : Apar θ j} (hc : c ≠ 0)
    {n : fixedGroup k θ} (hn : n ∈ NegRad (θ := θ) j) (hVe : V = yy hθ j c * n) :
    ∃ s : Apar θ j, ∃ V' ∈ Neg (θ := θ), ∃ u' ∈ Pos (θ := θ),
      xx hθ j s * (V * t * u) * (xx hθ j s)⁻¹ = V' * (tt hθ j (-1) * t) * u' := by
  have hval : 1 + (-2 * c⁻¹) * c = -1 := by field_simp; ring
  have hs : 1 + (-2 * c⁻¹) * c ≠ 0 := by rw [hval]; exact neg_ne_zero.2 one_ne_zero
  obtain ⟨V', hV', u', hu', hfl⟩ := flip_neg hθ j hV ht hu hn hVe (-2 * c⁻¹) hs
  have hl : Units.mk0 _ hs = (-1 : (Apar θ j)ˣ) := Units.ext (by simpa using hval)
  rw [hl] at hfl
  exact ⟨_, V', hV', u', hu', hfl⟩

/-- flip with `λ = -1` along the `X_{α_j}`-coordinate -/
theorem flip_pos_m1 (j) {V t u : fixedGroup k θ} (hV : V ∈ Neg (θ := θ))
    (ht : t ∈ ⨆ i, hHat k θ i) {q : fixedGroup k θ} (hq : q ∈ Rad (θ := θ) j) {b : Apar θ j}
    (hb : b ≠ 0) (hue : u = q * xx hθ j b) :
    ∃ s : Apar θ j, ∃ V' ∈ Neg (θ := θ), ∃ u' ∈ Pos (θ := θ),
      yy hθ j s * (V * t * u) * (yy hθ j s)⁻¹ = V' * (t * tt hθ j (-1)) * u' := by
  have hval : 1 + b * (-(2 * b⁻¹)) = -1 := by field_simp; ring
  have hs : 1 + b * (-(2 * b⁻¹)) ≠ 0 := by rw [hval]; exact neg_ne_zero.2 one_ne_zero
  obtain ⟨V', hV', u', hu', hfl⟩ := flip_pos hθ j hV ht hq hue (2 * b⁻¹) hs
  have hl : Units.mk0 _ hs = (-1 : (Apar θ j)ˣ) := Units.ext (by simpa using hval)
  rw [hl] at hfl
  exact ⟨_, V', hV', u', hu', hfl⟩

theorem map_neg_one_unit : Units.map (fixedFieldE6 θ).subtype.toMonoidHom
    (-1 : (fixedFieldE6 θ)ˣ) = (-1 : kˣ) := Units.ext (by simp)

include hθ in
/-- **Resolve at node 1.** A bad representative with `κ = -1`. -/
theorem resolve_alpha {V t u : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    (ht : t ∈ ⨆ i, hHat k θ i) (h3 : ρ (nd 3) = -1) (hκ : chiHom (nd 3) ρ = -1)
    (hV : V ∈ Neg (θ := θ)) (hu : u ∈ Pos (θ := θ)) : GoodCell θ (V * t * u) := by
  obtain ⟨c, n, hn, hVe⟩ := B.neg_decomp hθ ⟨2, by decide⟩ hV
  by_cases hc : c = 0
  · subst hc
    rw [yy_zero, one_mul] at hVe
    subst hVe
    obtain ⟨q, hq, b, hue⟩ := B.pos_decomp hθ ⟨2, by decide⟩ hu
    by_cases hb : b = 0
    · subst hb
      rw [xx_zero, mul_one] at hue
      subst hue
      exact good_of_weyl hθ h h3 hκ hn hq
    · obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_pos_m1 hθ ⟨2, by decide⟩ hV ht hq hb hue
      refine GoodCell.of_conj (yy hθ ⟨2, by decide⟩ s) hfl ⟨1, V', t * tt hθ ⟨2, by decide⟩ (-1), u', by group, hV', ?_, hu'⟩
      refine mem_G1N_of_rep hθ (rep_mul_right h (a := nd 3) rfl (map_fixed_unit (-1))
        (tt_val_nd3 hθ (-1))) ?_
      simp [Pi.mul_apply, h3, map_neg_one_unit]
  · obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_neg_m1 hθ ⟨2, by decide⟩ hV ht hu hc hn hVe
    refine GoodCell.of_conj (xx hθ ⟨2, by decide⟩ s) hfl ⟨1, V', tt hθ ⟨2, by decide⟩ (-1) * t, u', by group, hV', ?_, hu'⟩
    refine mem_G1N_of_rep hθ (rep_mul_left h (a := nd 3) rfl (map_fixed_unit (-1))
      (tt_val_nd3 hθ (-1))) ?_
    simp [Pi.mul_apply, h3, map_neg_one_unit]

end CFSG.LeanEval.Ore.TwistedE6Core
