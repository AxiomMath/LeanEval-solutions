module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Pivot
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Spectrum

/-!
# The spectrum of an isometry is closed under inversion (via nondegeneracy of the polar form)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem Bf_nondeg [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (v : Idx (m + 1) → K) (h : ∀ u, Bf b c v u = 0) : v = 0 := by
  have hE : ∀ i, v (.inl i) = 0 := fun i => by
    have := h (shp i 0 1 0 0); rw [Bf_shp] at this; simpa using this
  have hF : ∀ i, v (.inr (.inl i)) = 0 := fun i => by
    have := h (shp i 1 0 0 0); rw [Bf_shp] at this; simpa using this
  have h1 := h (shp 0 0 0 1 0)
  have h2 := h (shp 0 0 0 0 1)
  rw [Bf_shp, hE, hF] at h1 h2
  obtain ⟨e1, e2⟩ := aniso_nondeg b c hbc (v (.inr (.inr 0))) (v (.inr (.inr 1)))
    (by linear_combination h1) (by linear_combination h2)
  funext p
  rcases p with i | i | j
  · exact hE i
  · exact hF i
  · fin_cases j
    · exact e1
    · exact e2

theorem spec_inv [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {a : GL (Idx (m + 1)) K} (ha : a ∈ IsoG (Q (m + 1) K b c)) (ν : K)
    (hν : ¬ NoEig (a : Matrix (Idx (m + 1)) (Idx (m + 1)) K) ν) :
    ¬ NoEig (a : Matrix (Idx (m + 1)) (Idx (m + 1)) K) ν⁻¹ := by
  intro hno
  unfold NoEig at hν
  push Not at hν
  obtain ⟨v, hv0, hv⟩ := hν
  have hav : act a v = ν • v := hv
  have hν0 : ν ≠ 0 := by
    rintro rfl
    apply hv0
    have : act a⁻¹ (act a v) = act a⁻¹ 0 := by rw [hav, zero_smul]
    rw [act_inv_act] at this
    rw [this]
    exact (by simp [act] : act a⁻¹ 0 = 0)
  have hinv : act a⁻¹ v = ν⁻¹ • v := by
    have h1 : act a⁻¹ (act a v) = act a⁻¹ (ν • v) := by rw [hav]
    rw [act_inv_act, act_smul] at h1
    calc act a⁻¹ v = ν⁻¹ • (ν • act a⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hν0, one_smul]
      _ = ν⁻¹ • v := by rw [← h1]
  set f : (Idx (m + 1) → K) →ₗ[K] (Idx (m + 1) → K) :=
    Matrix.mulVecLin ((a : Matrix (Idx (m + 1)) (Idx (m + 1)) K) - ν⁻¹ • 1) with hf
  have hfapp : ∀ w, f w = act a w - ν⁻¹ • w := fun w => by
    simp [hf, Matrix.sub_mulVec, act]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    apply hno x hx0
    rw [hfapp] at hx
    exact sub_eq_zero.1 hx
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 hinj
  apply hv0
  apply Bf_nondeg b c hbc
  intro u
  obtain ⟨w, rfl⟩ := hsurj u
  rw [hfapp, Bf_sub_right, Bf_smul_right]
  have h2 := Bf_act_of_mem (b := b) (c := c) ha (act a⁻¹ v) w
  rw [act_act_inv, hinv, Bf_smul_left] at h2
  rw [h2]; ring

/-- For an isometry, a unit square avoiding the spectrum (and hence its inverse). -/
theorem exists_mu_iso [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {a : GL (Idx (m + 1)) K} (ha : a ∈ IsoG (Q (m + 1) K b c))
    (hq : 4 * (m + 1) + 6 ≤ Nat.card K) :
    ∃ μ : Kˣ, NoEig (a : Matrix (Idx (m + 1)) (Idx (m + 1)) K) ((μ * μ : Kˣ) : K) ∧
      NoEig (a : Matrix (Idx (m + 1)) (Idx (m + 1)) K) (((μ * μ)⁻¹ : Kˣ) : K) := by
  classical
  haveI := Fintype.ofFinite K
  set A : Matrix (Idx (m + 1)) (Idx (m + 1)) K := (a : Matrix (Idx (m + 1)) (Idx (m + 1)) K)
    with hA
  set B : Set K := {x : K | A.charpoly.eval x = 0} with hB
  have hBc : B.ncard ≤ 2 * (m + 1) + 2 := roots_ncard_le' A
  set F : Finset Kˣ := Finset.univ.filter (fun u : Kˣ => ¬ NoEig A (u : K)) with hF
  have hFc : F.card ≤ 2 * (m + 1) + 2 := by
    have : F.image (fun u : Kˣ => (u : K)) ⊆ B.toFinite.toFinset := by
      intro x hx
      simp only [Finset.mem_image, hF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine (Set.Finite.mem_toFinset _).2 ?_
      by_contra hne
      exact hu (noEig_of_eval A _ hne)
    rw [← Finset.card_image_of_injective _ Units.val_injective]
    exact (Finset.card_le_card this).trans (by rw [← Set.ncard_eq_toFinset_card B B.toFinite]; exact hBc)
  have hcard : Fintype.card Kˣ = Nat.card K - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
  obtain ⟨s, hs⟩ := exists_sq_not_mem F (by rw [hcard]; omega)
  have h1 : NoEig A ((s * s : Kˣ) : K) := by
    by_contra hne
    apply hs
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [pow_two] using hne
  refine ⟨s, h1, ?_⟩
  by_contra hne
  have := spec_inv b c hbc ha _ hne
  have e : ((((s * s)⁻¹ : Kˣ) : K))⁻¹ = ((s * s : Kˣ) : K) := by simp
  rw [e] at this
  exact this h1

end CFSG.LeanEval.Ore.OmegaMinus
