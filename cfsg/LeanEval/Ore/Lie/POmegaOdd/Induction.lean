module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaOdd.Skeleton

/-!
# Gauss step by Levi recursion (assembled from `Skeleton.lean`)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem conj_mem_comm {G : Type*} [Group G] {O : Subgroup G} {k w : G} (hk : k ∈ O)
    (hw : w ∈ ⁅O, O⁆) (hwO : w ∈ O) : k * w * k⁻¹ ∈ ⁅O, O⁆ := by
  have : k * w * k⁻¹ * w⁻¹ ∈ ⁅O, O⁆ := by
    simpa [commutatorElement_def] using Subgroup.commutator_mem_commutator hk hwO
  have e : k * w * k⁻¹ = (k * w * k⁻¹ * w⁻¹) * w := by group
  rw [e]; exact Subgroup.mul_mem _ this hw

theorem omega_le_iso (n : ℕ) : StatedOmega (StatedQuadOdd n K) ≤ IsoGrp (StatedQuadOdd n K) := by
  rw [statedOmega_eq_IsoGrp]
  refine Subgroup.closure_le _ |>.mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (IsoGrp (StatedQuadOdd n K)).mul_mem
    ((IsoGrp (StatedQuadOdd n K)).mul_mem
      ((IsoGrp (StatedQuadOdd n K)).mul_mem ha hb) ((IsoGrp (StatedQuadOdd n K)).inv_mem ha))
    ((IsoGrp (StatedQuadOdd n K)).inv_mem hb)

/-- The Gauss step, by induction on the rank, for `SpinKer`. -/
theorem gauss_induction [Finite K] (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ), 4 * n + 3 ≤ Nat.card K → ∀ g ∈ spinKer h2 n,
      ∃ k ∈ IsoGrp (StatedQuadOdd n K),
      ∃ u ∈ unipOdd (K := K) (fun a => - posOdd n a)
        (fun a b hab => posOdd_injective n (neg_injective hab)),
      ∃ v ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n),
      k * g * k⁻¹ = u * v := by
  intro n
  induction n with
  | zero =>
    intro _ g hg
    rw [spinKer_zero h2 hg]
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  | succ n ih =>
    intro hq g hg
    obtain ⟨k₀, hk₀, hpiv⟩ := exists_pivot n h2 (by omega) hg
    have hg₁ : k₀ * g * k₀⁻¹ ∈ spinKer h2 (n + 1) := spinKer_conj h2 _ hk₀ hg
    obtain ⟨a, ha, z, hz, g', hg', hdec⟩ :=
      levi_step n (spinKer_le_iso h2 _ hg₁) hpiv
    have hΩ' : g' ∈ spinKer h2 n := spinKer_of_levi h2 n hg' ha hz (hdec ▸ hg₁)
    obtain ⟨k', hk', u', hu', v', hv', hk'g⟩ := ih (by omega) g' hΩ'
    refine ⟨embGL n k' * k₀, Subgroup.mul_mem _ (embGL_mem_iso n hk') hk₀, 
      (embGL n k' * a * (embGL n k')⁻¹) * embGL n u', ?_,
      embGL n v' * (embGL n k' * z * (embGL n k')⁻¹), ?_, ?_⟩
    · exact Subgroup.mul_mem _ (by
        have := Zlow_unip n (embGL_conj_Zlow n hk' ha)
        exact this) (embGL_unip_neg n hu')
    · exact Subgroup.mul_mem _ (embGL_unip_pos n hv')
        (Zup_unip n (embGL_conj_Zup n hk' hz))
    · have e0 : k₀ * g * k₀⁻¹ = a * embGL n g' * z := hdec
      have e2 : embGL n k' * embGL n g' * (embGL n k')⁻¹ = embGL n (k' * g' * k'⁻¹) := by
        simp [map_mul, map_inv]
      calc embGL n k' * k₀ * g * (embGL n k' * k₀)⁻¹
          = embGL n k' * (k₀ * g * k₀⁻¹) * (embGL n k')⁻¹ := by group
        _ = (embGL n k' * a * (embGL n k')⁻¹) * (embGL n k' * embGL n g' * (embGL n k')⁻¹) *
            (embGL n k' * z * (embGL n k')⁻¹) := by rw [e0]; group
        _ = _ := by
          rw [e2, hk'g, map_mul]; group

end CFSG.LeanEval.Ore
