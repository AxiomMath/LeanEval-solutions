module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Step
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# Choosing a torus parameter `μ` avoiding the spectrum of `a` and `a⁻¹`-type values
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix Polynomial CFSG.LeanEval.Ore.SU3

variable {m : ℕ} {K : Type} [Field K]

theorem eval_charpoly_eq' {ι : Type} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι K) (x : K) :
    a.charpoly.eval x = (Matrix.scalar ι x - a).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.charmatrix_apply, h, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem noEig_of_eval (a : Matrix (Idx m) (Idx m) K) (ν : K) (h : a.charpoly.eval ν ≠ 0) :
    NoEig a ν := by
  intro v hv hc
  apply h
  rw [eval_charpoly_eq']
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, hc]
  ext i
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]

theorem roots_ncard_le' [Finite K] (a : Matrix (Idx m) (Idx m) K) :
    {x : K | a.charpoly.eval x = 0}.ncard ≤ 2 * m + 2 := by
  have hne : a.charpoly ≠ 0 := (Matrix.charpoly_monic a).ne_zero
  have := ncard_eval_zero_le a.charpoly hne
  rw [Matrix.charpoly_natDegree_eq_dim] at this
  have hc : Fintype.card (Idx m) = 2 * m + 2 := by simp [Idx]; ring
  rwa [hc] at this

/-- A square `s²` of a unit that is neither a root of `charpoly a` nor the inverse of one. -/
theorem exists_mu [Finite K] (a : Matrix (Idx m) (Idx m) K) (hq : 8 * m + 10 ≤ Nat.card K) :
    ∃ μ : Kˣ, NoEig a ((μ * μ : Kˣ) : K) ∧ NoEig a (((μ * μ)⁻¹ : Kˣ) : K) := by
  classical
  haveI := Fintype.ofFinite K
  set B : Set K := {x : K | a.charpoly.eval x = 0} with hB
  have hBc : B.ncard ≤ 2 * m + 2 := roots_ncard_le' a
  set F : Finset Kˣ := Finset.univ.filter
    (fun u : Kˣ => (u : K) ∈ B ∨ ((u : K))⁻¹ ∈ B) with hF
  have hF1 : (Finset.univ.filter (fun u : Kˣ => (u : K) ∈ B)).card ≤ B.ncard := by
    have : (Finset.univ.filter (fun u : Kˣ => (u : K) ∈ B)).image (fun u : Kˣ => (u : K)) ⊆
        B.toFinite.toFinset := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact (Set.Finite.mem_toFinset _).2 hu
    rw [← Finset.card_image_of_injective _ Units.val_injective]
    exact (Finset.card_le_card this).trans (by rw [Set.ncard_eq_toFinset_card B B.toFinite])
  have hF2 : (Finset.univ.filter (fun u : Kˣ => ((u : K))⁻¹ ∈ B)).card ≤ B.ncard := by
    have hinj : Function.Injective (fun u : Kˣ => ((u : K))⁻¹) := by
      intro u v h
      exact Units.val_injective (inv_injective h)
    have : (Finset.univ.filter (fun u : Kˣ => ((u : K))⁻¹ ∈ B)).image (fun u : Kˣ => ((u : K))⁻¹) ⊆
        B.toFinite.toFinset := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact (Set.Finite.mem_toFinset _).2 hu
    rw [← Finset.card_image_of_injective _ hinj]
    exact (Finset.card_le_card this).trans (by rw [Set.ncard_eq_toFinset_card B B.toFinite])
  have hFc : F.card ≤ 2 * (2 * m + 2) := by
    have : F ⊆ Finset.univ.filter (fun u : Kˣ => (u : K) ∈ B) ∪
        Finset.univ.filter (fun u : Kˣ => ((u : K))⁻¹ ∈ B) := by
      intro u hu
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    calc F.card ≤ _ := Finset.card_le_card this
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * (2 * m + 2) := by omega
  have hcard : Fintype.card Kˣ = Nat.card K - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
  obtain ⟨s, hs⟩ := exists_sq_not_mem F (by rw [hcard]; omega)
  refine ⟨s, ?_, ?_⟩
  · apply noEig_of_eval
    intro h0
    apply hs
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
    left
    simpa [hB, pow_two] using h0
  · apply noEig_of_eval
    intro h0
    apply hs
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
    right
    simpa [hB, pow_two] using h0

end CFSG.LeanEval.Ore.OmegaMinus
