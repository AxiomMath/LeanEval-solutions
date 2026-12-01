module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB6
public import LeanEval.Ore.Lie.TwistedE6.G.TwoGauss

/-!
# ²E₆: the exact flip (item T3-bit (A))

A big-cell element `V * t * u` with a nonzero `X_{-α_j}`-coordinate `c` of `V` (or `X_{α_j}`-coordinate
of `u`) is conjugate, inside the big cell, to `V' * (tt_j(λ) * t) * u'` with `λ = 1 + s c` (resp.
`1 - s b`), for any parameter `s` with `λ ≠ 0`.  Here `j` is a `GaussCore` index.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
theorem torus_conj_root {t x : fixedGroup k θ} (ht : t ∈ ⨆ i, hHat k θ i) {γ : Fin (Tag.rank .F4) → ℤ}
    (hγ : IsRoot .F4 γ) (hx : x ∈ twistedRootGroup k θ γ) :
    t * x * t⁻¹ ∈ twistedRootGroup k θ γ := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  have hγ' : γ ∈ (twistedDatum k θ).roots := by rw [twistedDatum_roots]; exact hγ
  exact (Subgroup.mem_normalizer_iff.1 (iSup_le_normalizer_rootGroup hct hγ' ht) x).1 hx

include hθ in
theorem torus_conj_root_inv {t x : fixedGroup k θ} (ht : t ∈ ⨆ i, hHat k θ i)
    {γ : Fin (Tag.rank .F4) → ℤ} (hγ : IsRoot .F4 γ) (hx : x ∈ twistedRootGroup k θ γ) :
    t⁻¹ * x * t ∈ twistedRootGroup k θ γ := by
  simpa using torus_conj_root hθ (inv_mem ht) hγ hx

theorem tt_mem_levi (j) (a : (Apar θ j)ˣ) : tt hθ j a ∈ Levi hθ j := tor_le_levi hθ j (tt_mem_tor hθ j a)

/-- **Flip along `X_{-α_j}`-coordinate**: conjugation by `xx s`. -/
theorem flip_neg (j) {V t u : fixedGroup k θ} (hV : V ∈ Neg (θ := θ))
    (ht : t ∈ ⨆ i, hHat k θ i) (hu : u ∈ Pos (θ := θ)) {c : Apar θ j} {n : fixedGroup k θ}
    (hn : n ∈ NegRad (θ := θ) j) (hVe : V = yy hθ j c * n) (s : Apar θ j) (hs : 1 + s * c ≠ 0) :
    ∃ V' ∈ Neg (θ := θ), ∃ u' ∈ Pos (θ := θ),
      xx hθ j s * (V * t * u) * (xx hθ j s)⁻¹ =
        V' * (tt hθ j (Units.mk0 _ hs) * t) * u' := by
  have hxinv : (xx hθ j s)⁻¹ = xx hθ j (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← xx_add, add_neg_cancel, xx_zero]
  set s' := s / (1 + s * c) with hs'
  set h := tt hθ j (Units.mk0 _ hs) with hh
  have hx' : xx hθ j s' ∈ Levi hθ j := xx_mem_levi hθ j s'
  have hhL : h ∈ Levi hθ j := tt_mem_levi hθ j _
  obtain ⟨n₁, hn₁, he₁⟩ : ∃ n₁ ∈ NegRad (θ := θ) j, xx hθ j s' * n = n₁ * xx hθ j s' :=
    ⟨xx hθ j s' * n * (xx hθ j s')⁻¹, A.conj_negrad hθ j hx' hn, by group⟩
  obtain ⟨n₂, hn₂, he₂⟩ : ∃ n₂ ∈ NegRad (θ := θ) j, h * n₁ = n₂ * h :=
    ⟨h * n₁ * h⁻¹, A.conj_negrad hθ j hhL hn₁, by group⟩
  have hp : (t⁻¹ * xx hθ j s' * t) ∈ twistedRootGroup k θ (Pi.single (fnode j) 1) :=
    torus_conj_root_inv hθ ht (A.single_isRoot _) (A.xx_mem_root hθ j s')
  have hpPos : t⁻¹ * xx hθ j s' * t ∈ Pos (θ := θ) :=
    A.root_le_pos (A.single_isRoot _) (by rw [A.single_ht]; norm_num) hp
  refine ⟨yy hθ j (c / (1 + s * c)) * n₂, mul_mem (A.yy_mem_neg hθ j _) (A.negrad_le_neg j hn₂),
    (t⁻¹ * xx hθ j s' * t) * u * xx hθ j (-s),
    mul_mem (mul_mem hpPos hu) (A.xx_mem_pos hθ j _), ?_⟩
  have r := rank_one hθ j s c hs
  rw [hxinv, hVe]
  calc xx hθ j s * (yy hθ j c * n * t * u) * xx hθ j (-s)
      = (xx hθ j s * yy hθ j c) * n * t * u * xx hθ j (-s) := by group
    _ = (yy hθ j (c / (1 + s * c)) * h * xx hθ j s') * n * t * u * xx hθ j (-s) := by
        rw [r]
    _ = yy hθ j (c / (1 + s * c)) * h * (xx hθ j s' * n) * t * u * xx hθ j (-s) := by group
    _ = yy hθ j (c / (1 + s * c)) * (h * n₁) * xx hθ j s' * t * u * xx hθ j (-s) := by
        rw [he₁]; group
    _ = yy hθ j (c / (1 + s * c)) * (n₂ * h) * xx hθ j s' * t * u * xx hθ j (-s) := by
        rw [he₂]
    _ = _ := by group

include hθ in
theorem torus_normalizes_rad (j) {t q : fixedGroup k θ} (ht : t ∈ ⨆ i, hHat k θ i)
    (hq : q ∈ Rad (θ := θ) j) : t * q * t⁻¹ ∈ Rad (θ := θ) j := by
  rw [A.rad_eq] at hq ⊢
  exact (Subgroup.mem_normalizer_iff.1 (A.hHat_le_normalizer_pos hθ (fnode j) ht) q).1 hq

/-- **Flip along the `X_{α_j}`-coordinate**: conjugation by `yy s`. -/
theorem flip_pos (j) {V t u : fixedGroup k θ} (hV : V ∈ Neg (θ := θ))
    (htT : t ∈ ⨆ i, hHat k θ i) {q : fixedGroup k θ} (hq : q ∈ Rad (θ := θ) j) {b : Apar θ j}
    (hue : u = q * xx hθ j b) (s : Apar θ j) (hs : 1 + b * (-s) ≠ 0) :
    ∃ V' ∈ Neg (θ := θ), ∃ u' ∈ Pos (θ := θ),
      yy hθ j s * (V * t * u) * (yy hθ j s)⁻¹ =
        V' * (t * tt hθ j (Units.mk0 _ hs)) * u' := by
  have hyinv : (yy hθ j s)⁻¹ = yy hθ j (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← yy_add, add_neg_cancel, yy_zero]
  set c' := -s / (1 + b * (-s)) with hc'
  set b' := b / (1 + b * (-s)) with hb'
  set h := tt hθ j (Units.mk0 _ hs) with hh
  have hhL : h ∈ Levi hθ j := tt_mem_levi hθ j _
  have hhT : h ∈ ⨆ i, hHat k θ i := Subgroup.mem_iSup_of_mem (fnode j) (A.tt_mem_hHat hθ j _)
  obtain ⟨q₁, hq₁, he₁⟩ : ∃ q₁ ∈ Rad (θ := θ) j, q * yy hθ j c' = yy hθ j c' * q₁ := by
    refine ⟨(yy hθ j c')⁻¹ * q * yy hθ j c', ?_, by group⟩
    have hyn := A.yy_mem_normalizer_pos hθ j (-c')
    rw [A.rad_eq]
    have := (Subgroup.mem_normalizer_iff.1 hyn q).1 (by rwa [A.rad_eq] at hq)
    have e : yy hθ j (-c') * q * (yy hθ j (-c'))⁻¹ = (yy hθ j c')⁻¹ * q * yy hθ j c' := by
      have h1 : yy hθ j (-c') = (yy hθ j c')⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]
      rw [h1, inv_inv]
    rwa [e] at this
  obtain ⟨q₂, hq₂, he₂⟩ : ∃ q₂ ∈ Rad (θ := θ) j, q₁ * h = h * q₂ :=
    ⟨h⁻¹ * q₁ * h, by simpa using torus_normalizes_rad hθ j (inv_mem hhT) hq₁, by group⟩
  have hy : t * yy hθ j c' * t⁻¹ ∈ twistedRootGroup k θ (-Pi.single (fnode j) 1) :=
    torus_conj_root hθ htT (by simpa using isRoot_neg_single _ (fnode j)) (A.yy_mem_root hθ j c')
  have hyNeg : t * yy hθ j c' * t⁻¹ ∈ Neg (θ := θ) :=
    A.root_le_neg (by simpa using isRoot_neg_single _ (fnode j))
      (by simp [ht, Finset.sum_pi_single']) hy
  refine ⟨yy hθ j s * V * (t * yy hθ j c' * t⁻¹), mul_mem (mul_mem (A.yy_mem_neg hθ j _) hV) hyNeg,
    q₂ * xx hθ j b', mul_mem (A.rad_le_pos j hq₂) (A.xx_mem_pos hθ j _), ?_⟩
  have r := rank_one hθ j b (-s) hs
  rw [hyinv, hue]
  calc yy hθ j s * (V * t * (q * xx hθ j b)) * yy hθ j (-s)
      = yy hθ j s * V * t * q * (xx hθ j b * yy hθ j (-s)) := by group
    _ = yy hθ j s * V * t * q * (yy hθ j c' * h * xx hθ j b') := by rw [r]
    _ = yy hθ j s * V * t * (q * yy hθ j c') * h * xx hθ j b' := by group
    _ = yy hθ j s * V * t * (yy hθ j c' * q₁) * h * xx hθ j b' := by rw [he₁]
    _ = yy hθ j s * V * (t * yy hθ j c' * t⁻¹) * t * (q₁ * h) * xx hθ j b' := by group
    _ = yy hθ j s * V * (t * yy hθ j c' * t⁻¹) * t * (h * q₂) * xx hθ j b' := by rw [he₂]
    _ = _ := by group

end CFSG.LeanEval.Ore.TwistedE6Core
