module

public import LeanEval.Ore.Lie.POmegaPlus.ParityFlip

/-!
# The swap `τ = swap (e_{i₀}, f_{i₀})` flips `ρ` on the right
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- The transposition of the basis vectors `e_{i₀}` and `f_{i₀}`. -/
@[expose] def tauPerm (i0 : Fin n) : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.swap (Sum.inl i0) (Sum.inr i0)

/-- Its matrix: `(M *ᵥ v) p = v (σ p)`. -/
@[expose] def tauMatP (K : Type) [Field K] (i0 : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.of fun p q => if q = tauPerm i0 p then 1 else 0

theorem tauMatP_mul_self (i0 : Fin n) : tauMatP K i0 * tauMatP K i0 = 1 := by
  ext p r
  simp only [Matrix.mul_apply, tauMatP, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (tauPerm i0 p)]
  · simp [tauPerm, Equiv.swap_apply_self, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

/-- The transposition as an element of `GL`. -/
@[expose] def tauGLP (K : Type) [Field K] (i0 : Fin n) : GL (Fin n ⊕ Fin n) K :=
  ⟨tauMatP K i0, tauMatP K i0, tauMatP_mul_self i0, tauMatP_mul_self i0⟩

theorem tauMatP_mulVec (i0 : Fin n) (v : Fin n ⊕ Fin n → K) (p : Fin n ⊕ Fin n) :
    (tauMatP K i0 *ᵥ v) p = v (tauPerm i0 p) := by
  simp [tauMatP, Matrix.mulVec, dotProduct]

theorem tauGLP_mem (i0 : Fin n) : tauGLP K i0 ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  have hv := sum_elim_eta v
  have e : (tauMatP K i0 *ᵥ v) = Sum.elim (fun i => if i = i0 then v (Sum.inr i0) else v (Sum.inl i))
      (fun i => if i = i0 then v (Sum.inl i0) else v (Sum.inr i)) := by
    funext p
    rw [tauMatP_mulVec]
    rcases p with i | i
    · by_cases h : i = i0
      · subst h; simp [tauPerm]
      · simp [tauPerm, h, Equiv.swap_apply_of_ne_of_ne]
    · by_cases h : i = i0
      · subst h; simp [tauPerm]
      · simp [tauPerm, h, Equiv.swap_apply_of_ne_of_ne]
  show StatedQuadPlus n K (tauMatP K i0 *ᵥ v) = StatedQuadPlus n K v
  rw [e, ← hv, quadPlus_elim]
  simp only [sum_elim_eta, Sum.elim_inl, Sum.elim_inr]
  show _ ⬝ᵥ _ = StatedQuadPlus n K (Sum.elim _ _)
  rw [quadPlus_elim]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = i0
  · subst h; simp [mul_comm]
  · simp [h]

theorem toBlocks₂₁_mul_tau (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (i0 : Fin n) :
    toBlocks₂₁ (g * tauMatP K i0) = (toBlocks₂₁ g).updateCol i0 (fun i => toBlocks₂₂ g i i0) := by
  ext i j
  simp only [toBlocks₂₁, toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply, tauMatP, updateCol_apply]
  rw [Finset.sum_eq_single (tauPerm i0 (Sum.inl j))]
  · by_cases h : j = i0
    · subst h; simp [tauPerm]
    · simp [tauPerm, h, Equiv.swap_apply_of_ne_of_ne]
  · intro b _ hb
    have : Sum.inl j ≠ tauPerm i0 b := by
      intro h; apply hb
      rw [h]; simp [tauPerm]
    simp [this]
  · simp

/-- The rows of an isometry also satisfy `Alt (D Cᵀ)`. -/
theorem iso_row_alt (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    Alt (toBlocks₂₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
      (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))ᵀ) := by
  have h := (iso_relations g⁻¹ ((isoGrp (StatedQuadPlus n K)).inv_mem hg)).1
  rw [iso_inv_val g hg] at h
  simpa using h

theorem rho_mul_tau (i0 : Fin n) (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    rho (g * tauGLP K i0) = rho g + 1 := by
  obtain ⟨h1, -, h3⟩ := iso_relations g hg
  have h4 := iso_row_alt g hg
  have hτ : ((tauGLP K i0 : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      tauMatP K i0 := rfl
  have e := toBlocks₂₁_mul_tau (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i0
  unfold rho
  rw [Units.val_mul, hτ, e]
  exact flip_rank h1 h3 h4 i0

end CFSG.LeanEval.Ore
