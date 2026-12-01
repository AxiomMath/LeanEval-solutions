module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Assembly

/-!
# ³D₄(3) route P: cover data for a Levi core (`CoverDatum`)

`CoverDatum hσ S`: `ρ₁(S) = c₀ d₀` with `c₀, d₀ ∈ Levi ⟨1⟩`, `c₀` fpf on `NegRad ⟨1⟩`, `d₀` fpf
on `Rad ⟨1⟩` and `n c₀⁻¹ n⁻¹ = d₀` for some `n ∈ G` (not necessarily in the Levi).
* `datum_mem`: then every `g` with `k g k⁻¹ = x ρ₁(S) y` (`x ∈ NegRad`, `y ∈ Rad`) is a commutator.
* `CoverDatum.conj`: the datum is invariant under conjugation by `Levi ⟨1⟩`.
* `datum_of_cover`: an `H`-cover `S = M (N M⁻¹ N⁻¹)` with `Q3FpfM σ M` gives a datum (`q3_fpf`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4

variable {K : Type} [Field K] {σ : K →+* K}

/-- cover datum for the Levi core `ρ₁(S)` -/
@[expose] def CoverDatum (hσ : ∀ c, σ (σ (σ c)) = c) (S : Matrix.SpecialLinearGroup (Fin 2) K) :
    Prop :=
  ∃ c₀ d₀ n : twistedGroup σ, c₀ ∈ Levi hσ ⟨1, by decide⟩ ∧ d₀ ∈ Levi hσ ⟨1, by decide⟩ ∧
    rho hσ ⟨1, by decide⟩ S = c₀ * d₀ ∧
    (∀ y ∈ NegRad (σ := σ) ⟨1, by decide⟩, c₀ * y = y * c₀ → y = 1) ∧
    (∀ y ∈ Rad (σ := σ) ⟨1, by decide⟩, d₀ * y = y * d₀ → y = 1) ∧
    n * c₀⁻¹ * n⁻¹ = d₀

variable (hσ : ∀ c, σ (σ (σ c)) = c)

theorem levi_norm_rad {u : twistedGroup σ} (hu : u ∈ Levi hσ ⟨1, by decide⟩) :
    u ∈ Subgroup.normalizer (Rad (σ := σ) ⟨1, by decide⟩ : Set (twistedGroup σ)) := by
  obtain ⟨⟨FR, -⟩, -⟩ := radFilt_tw hσ ⟨1, by decide⟩
  have := FR.norm 1 le_rfl hu
  rwa [FR.first] at this

theorem levi_norm_negRad {u : twistedGroup σ} (hu : u ∈ Levi hσ ⟨1, by decide⟩) :
    u ∈ Subgroup.normalizer (NegRad (σ := σ) ⟨1, by decide⟩ : Set (twistedGroup σ)) := by
  obtain ⟨-, ⟨FN, -⟩⟩ := radFilt_tw hσ ⟨1, by decide⟩
  have := FN.norm 1 le_rfl hu
  rwa [FN.first] at this

/-- **A cover datum makes the Gauss-decomposed element a commutator.** -/
theorem datum_mem [Finite K] {S : Matrix.SpecialLinearGroup (Fin 2) K} (hS : CoverDatum hσ S)
    {g kk x y : twistedGroup σ} (hx : x ∈ NegRad (σ := σ) ⟨1, by decide⟩)
    (hy : y ∈ Rad (σ := σ) ⟨1, by decide⟩) (he : kk * g * kk⁻¹ = x * rho hσ ⟨1, by decide⟩ S * y) :
    g ∈ commutatorSet (twistedGroup σ) := by
  obtain ⟨c₀, d₀, n, hc, hd, hcd, hfc, hfd, hn⟩ := hS
  haveI : Finite (twistedGroup σ) := inferInstance
  refine mem_commutatorSet_of_parabolic (Rad (σ := σ) ⟨1, by decide⟩)
    (NegRad (σ := σ) ⟨1, by decide⟩) g
    ⟨kk, x, c₀, d₀, n, y, hx, hy, by rw [he, hcd], hn.symm, levi_norm_negRad hσ hc,
      levi_norm_rad hσ hd, hfc, hfd⟩

/-- fixed-point-freeness is invariant under conjugation by an element normalising the subgroup -/
theorem fpf_conj {G : Type*} [Group G] {H : Subgroup G} {u c : G}
    (hu : u ∈ Subgroup.normalizer (H : Set G)) (hc : ∀ y ∈ H, c * y = y * c → y = 1) :
    ∀ y ∈ H, (u * c * u⁻¹) * y = y * (u * c * u⁻¹) → y = 1 := by
  intro y hy hyc
  have hy' : u⁻¹ * y * u ∈ H := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hu) y).1 hy
    simpa using this
  have h1 : c * (u⁻¹ * y * u) = (u⁻¹ * y * u) * c := by
    calc c * (u⁻¹ * y * u) = u⁻¹ * (u * c * u⁻¹ * y) * u := by group
      _ = u⁻¹ * (y * (u * c * u⁻¹)) * u := by rw [hyc]
      _ = _ := by group
  have := hc _ hy' h1
  calc y = u * (u⁻¹ * y * u) * u⁻¹ := by group
    _ = 1 := by rw [this]; group

/-- **Levi-conjugation invariance.** -/
theorem CoverDatum.conj {S S' : Matrix.SpecialLinearGroup (Fin 2) K} (hS : CoverDatum hσ S)
    {u : twistedGroup σ} (hu : u ∈ Levi hσ ⟨1, by decide⟩)
    (h : rho hσ ⟨1, by decide⟩ S' = u * rho hσ ⟨1, by decide⟩ S * u⁻¹) : CoverDatum hσ S' := by
  obtain ⟨c₀, d₀, n, hc, hd, hcd, hfc, hfd, hn⟩ := hS
  refine ⟨u * c₀ * u⁻¹, u * d₀ * u⁻¹, u * n * u⁻¹, mul_mem (mul_mem hu hc) (inv_mem hu),
    mul_mem (mul_mem hu hd) (inv_mem hu), by rw [h, hcd]; group,
    fpf_conj (levi_norm_negRad hσ hu) hfc, fpf_conj (levi_norm_rad hσ hu) hfd, ?_⟩
  rw [← hn]; group

/-- **Nondegenerate cores** (from an `H`-cover). -/
theorem datum_of_cover [Finite K] (hneg : ¬ IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    {S : Matrix.SpecialLinearGroup (Fin 2) K} {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det = -1)
    (hN : N.det = 1 ∨ N.det = -1) (hF : Q3FpfM σ M)
    (hSM : (S : Matrix (Fin 2) (Fin 2) K) = M * (N * M⁻¹ * N⁻¹)) : CoverDatum hσ S := by
  obtain ⟨n, hn, hcd⟩ := levi_comm hσ hM hN hSM
  have hfpf := q3_fpf hσ hneg h2 hM hF (A := gSL M hM) rfl
  have hcL : cM hσ (gSL M hM) ∈ Levi hσ ⟨1, by decide⟩ :=
    mul_mem (tor_le_levi hσ _ (tt_mem_tor hσ _ _))
      ((le_sup_left : (rho hσ ⟨1, by decide⟩).range ≤ Levi hσ ⟨1, by decide⟩) ⟨_, rfl⟩)
  refine ⟨cM hσ (gSL M hM), n * (cM hσ (gSL M hM))⁻¹ * n⁻¹, n, hcL,
    mul_mem (mul_mem hn (inv_mem hcL)) (inv_mem hn), hcd.symm, hfpf.2, ?_, rfl⟩
  have := fpf_conj (levi_norm_rad hσ hn) (c := (cM hσ (gSL M hM))⁻¹)
    (fun y hy hyc => hfpf.1 y hy (by
      calc cM hσ (gSL M hM) * y = cM hσ (gSL M hM) * (y * (cM hσ (gSL M hM))⁻¹) *
            cM hσ (gSL M hM) := by group
        _ = cM hσ (gSL M hM) * ((cM hσ (gSL M hM))⁻¹ * y) * cM hσ (gSL M hM) := by rw [hyc]
        _ = _ := by group))
  exact this

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
