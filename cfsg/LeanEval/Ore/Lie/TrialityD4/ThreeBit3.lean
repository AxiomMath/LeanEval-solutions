module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit2

/-!
# ²E₆: the exact flip (item T3-bit (A))

A big-cell element `V * t * u` with a nonzero `X_{-α_j}`-coordinate `c` of `V` (or `X_{α_j}`-coordinate
of `u`) is conjugate, inside the big cell, to `V' * (tt_j(λ) * t) * u'` with `λ = 1 + s c` (resp.
`1 - s b`), for any parameter `s` with `λ ≠ 0`.  Here `j` is a `GaussCore` index.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedD4
  CFSG.LieType.RootSystem CFSG.LieType.Universal

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
theorem torus_conj_root {t x : twistedGroup σ} (ht : t ∈ ⨆ i, hHat σ i) {γ : Fin (Tag.rank .G2) → ℤ}
    (hγ : IsRoot .G2 γ) (hx : x ∈ twistedRootGroup σ γ) :
    t * x * t⁻¹ ∈ twistedRootGroup σ γ := by
  have hct := twistedDatum_isCTGroupDatum σ hσ
  have hγ' : γ ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact hγ
  exact (Subgroup.mem_normalizer_iff.1 (iSup_le_normalizer_rootGroup hct hγ' ht) x).1 hx

include hσ in
theorem torus_conj_root_inv {t x : twistedGroup σ} (ht : t ∈ ⨆ i, hHat σ i)
    {γ : Fin (Tag.rank .G2) → ℤ} (hγ : IsRoot .G2 γ) (hx : x ∈ twistedRootGroup σ γ) :
    t⁻¹ * x * t ∈ twistedRootGroup σ γ := by
  simpa using torus_conj_root hσ (inv_mem ht) hγ hx

theorem tt_mem_levi (j) (a : (Apar σ j)ˣ) : tt hσ j a ∈ Levi hσ j := tor_le_levi hσ j (tt_mem_tor hσ j a)

/-- **Flip along `X_{-α_j}`-coordinate**: conjugation by `xx s`. -/
theorem flip_neg (j) {V t u : twistedGroup σ} (hV : V ∈ Neg (σ := σ))
    (ht : t ∈ ⨆ i, hHat σ i) (hu : u ∈ Pos (σ := σ)) {c : Apar σ j} {n : twistedGroup σ}
    (hn : n ∈ NegRad (σ := σ) j) (hVe : V = yy hσ j c * n) (s : Apar σ j) (hs : 1 + s * c ≠ 0) :
    ∃ V' ∈ Neg (σ := σ), ∃ u' ∈ Pos (σ := σ),
      xx hσ j s * (V * t * u) * (xx hσ j s)⁻¹ =
        V' * (tt hσ j (Units.mk0 _ hs) * t) * u' := by
  have hxinv : (xx hσ j s)⁻¹ = xx hσ j (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← xx_add, add_neg_cancel, xx_zero]
  set s' := s / (1 + s * c) with hs'
  set h := tt hσ j (Units.mk0 _ hs) with hh
  have hx' : xx hσ j s' ∈ Levi hσ j := xx_mem_levi hσ j s'
  have hhL : h ∈ Levi hσ j := tt_mem_levi hσ j _
  obtain ⟨n₁, hn₁, he₁⟩ : ∃ n₁ ∈ NegRad (σ := σ) j, xx hσ j s' * n = n₁ * xx hσ j s' :=
    ⟨xx hσ j s' * n * (xx hσ j s')⁻¹, A.conj_negrad hσ j hx' hn, by group⟩
  obtain ⟨n₂, hn₂, he₂⟩ : ∃ n₂ ∈ NegRad (σ := σ) j, h * n₁ = n₂ * h :=
    ⟨h * n₁ * h⁻¹, A.conj_negrad hσ j hhL hn₁, by group⟩
  have hp : (t⁻¹ * xx hσ j s' * t) ∈ twistedRootGroup σ (Pi.single (j) 1) :=
    torus_conj_root_inv hσ ht (A.single_isRoot _) (A.xx_mem_root hσ j s')
  have hpPos : t⁻¹ * xx hσ j s' * t ∈ Pos (σ := σ) :=
    A.root_le_pos (A.single_isRoot _) (by rw [A.single_ht]; norm_num) hp
  refine ⟨yy hσ j (c / (1 + s * c)) * n₂, mul_mem (A.yy_mem_neg hσ j _) (A.negrad_le_neg j hn₂),
    (t⁻¹ * xx hσ j s' * t) * u * xx hσ j (-s),
    mul_mem (mul_mem hpPos hu) (A.xx_mem_pos hσ j _), ?_⟩
  have r := rank_one hσ j s c hs
  rw [hxinv, hVe]
  calc xx hσ j s * (yy hσ j c * n * t * u) * xx hσ j (-s)
      = (xx hσ j s * yy hσ j c) * n * t * u * xx hσ j (-s) := by group
    _ = (yy hσ j (c / (1 + s * c)) * h * xx hσ j s') * n * t * u * xx hσ j (-s) := by
        rw [r]
    _ = yy hσ j (c / (1 + s * c)) * h * (xx hσ j s' * n) * t * u * xx hσ j (-s) := by group
    _ = yy hσ j (c / (1 + s * c)) * (h * n₁) * xx hσ j s' * t * u * xx hσ j (-s) := by
        rw [he₁]; group
    _ = yy hσ j (c / (1 + s * c)) * (n₂ * h) * xx hσ j s' * t * u * xx hσ j (-s) := by
        rw [he₂]
    _ = _ := by group

include hσ in
theorem torus_normalizes_rad (j) {t q : twistedGroup σ} (ht : t ∈ ⨆ i, hHat σ i)
    (hq : q ∈ Rad (σ := σ) j) : t * q * t⁻¹ ∈ Rad (σ := σ) j := by
  rw [A.rad_eq] at hq ⊢
  exact (Subgroup.mem_normalizer_iff.1 (A.hHat_le_normalizer_pos hσ j ht) q).1 hq

/-- **Flip along the `X_{α_j}`-coordinate**: conjugation by `yy s`. -/
theorem flip_pos (j) {V t u : twistedGroup σ} (hV : V ∈ Neg (σ := σ))
    (htT : t ∈ ⨆ i, hHat σ i) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j) {b : Apar σ j}
    (hue : u = q * xx hσ j b) (s : Apar σ j) (hs : 1 + b * (-s) ≠ 0) :
    ∃ V' ∈ Neg (σ := σ), ∃ u' ∈ Pos (σ := σ),
      yy hσ j s * (V * t * u) * (yy hσ j s)⁻¹ =
        V' * (t * tt hσ j (Units.mk0 _ hs)) * u' := by
  have hyinv : (yy hσ j s)⁻¹ = yy hσ j (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← yy_add, add_neg_cancel, yy_zero]
  set c' := -s / (1 + b * (-s)) with hc'
  set b' := b / (1 + b * (-s)) with hb'
  set h := tt hσ j (Units.mk0 _ hs) with hh
  have hhL : h ∈ Levi hσ j := tt_mem_levi hσ j _
  have hhT : h ∈ ⨆ i, hHat σ i := Subgroup.mem_iSup_of_mem (j) (A.tt_mem_hHat hσ j _)
  obtain ⟨q₁, hq₁, he₁⟩ : ∃ q₁ ∈ Rad (σ := σ) j, q * yy hσ j c' = yy hσ j c' * q₁ := by
    refine ⟨(yy hσ j c')⁻¹ * q * yy hσ j c', ?_, by group⟩
    have hyn := A.yy_mem_normalizer_pos hσ j (-c')
    rw [A.rad_eq]
    have := (Subgroup.mem_normalizer_iff.1 hyn q).1 (by rwa [A.rad_eq] at hq)
    have e : yy hσ j (-c') * q * (yy hσ j (-c'))⁻¹ = (yy hσ j c')⁻¹ * q * yy hσ j c' := by
      have h1 : yy hσ j (-c') = (yy hσ j c')⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]
      rw [h1, inv_inv]
    rwa [e] at this
  obtain ⟨q₂, hq₂, he₂⟩ : ∃ q₂ ∈ Rad (σ := σ) j, q₁ * h = h * q₂ :=
    ⟨h⁻¹ * q₁ * h, by simpa using torus_normalizes_rad hσ j (inv_mem hhT) hq₁, by group⟩
  have hy : t * yy hσ j c' * t⁻¹ ∈ twistedRootGroup σ (-Pi.single (j) 1) :=
    torus_conj_root hσ htT (by simpa using isRoot_neg_single _ (j)) (A.yy_mem_root hσ j c')
  have hyNeg : t * yy hσ j c' * t⁻¹ ∈ Neg (σ := σ) :=
    A.root_le_neg (by simpa using isRoot_neg_single _ (j))
      (by simp [ht, Finset.sum_pi_single']) hy
  refine ⟨yy hσ j s * V * (t * yy hσ j c' * t⁻¹), mul_mem (mul_mem (A.yy_mem_neg hσ j _) hV) hyNeg,
    q₂ * xx hσ j b', mul_mem (A.rad_le_pos j hq₂) (A.xx_mem_pos hσ j _), ?_⟩
  have r := rank_one hσ j b (-s) hs
  rw [hyinv, hue]
  calc yy hσ j s * (V * t * (q * xx hσ j b)) * yy hσ j (-s)
      = yy hσ j s * V * t * q * (xx hσ j b * yy hσ j (-s)) := by group
    _ = yy hσ j s * V * t * q * (yy hσ j c' * h * xx hσ j b') := by rw [r]
    _ = yy hσ j s * V * t * (q * yy hσ j c') * h * xx hσ j b' := by group
    _ = yy hσ j s * V * t * (yy hσ j c' * q₁) * h * xx hσ j b' := by rw [he₁]
    _ = yy hσ j s * V * (t * yy hσ j c' * t⁻¹) * t * (q₁ * h) * xx hσ j b' := by group
    _ = yy hσ j s * V * (t * yy hσ j c' * t⁻¹) * t * (h * q₂) * xx hσ j b' := by rw [he₂]
    _ = _ := by group

end CFSG.LeanEval.Ore.TrialityD4Core
