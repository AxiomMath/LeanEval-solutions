module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviMem

/-!
# Route P, ²E₆ Levi identification: `ψ(SL₃) ≤ LeviP`, `NegL = A₁ · ψ(LowerUT)`, `PosL = A₁ · ψ(UpperUT)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem root0_le_LeviP {β} (hβ : IsRoot .F4 β) (h0 : wt1 β = 0) :
    twistedRootGroup k θ β ≤ LeviP k θ hθ :=
  le_trans (le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0}) =>
    twistedRootGroup k θ β) β ⟨(mem_roots_iff k θ).2 hβ, h0⟩ le_rfl) le_sup_left

theorem wt1_single_nf (i : Fin (Tag.rank .F4)) (hi : i ≠ ⟨1, by decide⟩) :
    wt1 (Pi.single i 1 : Fin (Tag.rank .F4) → ℤ) = 0 := by
  rw [wt1_apply, Pi.single_eq_of_ne (Ne.symm hi)]

theorem w0_b2 : wt1 (Pi.single (nf 2) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := wt1_single_nf _ (by decide)
theorem w0_b3 : wt1 (Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := wt1_single_nf _ (by decide)
theorem w0_nb2 : wt1 (-Pi.single (nf 2) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := by
  rw [map_neg, w0_b2, neg_zero]
theorem w0_nb3 : wt1 (-Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := by
  rw [map_neg, w0_b3, neg_zero]
theorem w0_nb23 : wt1 (-Pi.single (nf 2) 1 + -Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := by
  rw [map_add, w0_nb2, w0_nb3, add_zero]
theorem w0_b32 : wt1 (Pi.single (nf 3) 1 + Pi.single (nf 2) 1 : Fin (Tag.rank .F4) → ℤ) = 0 := by
  rw [map_add, w0_b2, w0_b3, add_zero]

theorem ht_single' (i : Fin (Tag.rank .F4)) : ht (Pi.single i 1 : Fin (Tag.rank .F4) → ℤ) = 1 := by
  simp [ht, Finset.sum_pi_single']
theorem ht_neg_single' (i : Fin (Tag.rank .F4)) : ht (-Pi.single i 1 : Fin (Tag.rank .F4) → ℤ) = -1 := by
  simp [ht, Finset.sum_pi_single']

theorem ht_add' (u v : Fin (Tag.rank .F4) → ℤ) : ht (u + v) = ht u + ht v := by
  simp [ht, Finset.sum_add_distrib]

theorem psi_mem_LeviP (g : SL(3, k)) : psiLevi θ hθ g ∈ LeviP k θ hθ := by
  have hle : (LeviP k θ hθ).comap (psiLevi θ hθ) = ⊤ := by
    rw [eq_top_iff, ← closure_Gen4, Subgroup.closure_le]
    rintro h ⟨c, rfl | rfl | rfl | rfl⟩
    · exact root0_le_LeviP hθ isRoot_b3 w0_b3 (psi_t01_mem hθ c)
    · exact root0_le_LeviP hθ isRoot_nb3 w0_nb3 (psi_t10_mem hθ c)
    · exact root0_le_LeviP hθ isRoot_b2 w0_b2 (psi_t12_mem hθ c)
    · exact root0_le_LeviP hθ isRoot_nb2 w0_nb2 (psi_t21_mem hθ c)
  have h2 : g ∈ (LeviP k θ hθ).comap (psiLevi θ hθ) := by rw [hle]; trivial
  exact h2

theorem psi_lower_mem_NegL {L : SL(3, k)} (hL : L ∈ LowerUT k) : psiLevi θ hθ L ∈ NegL k θ := by
  have : LowerUT k ≤ (NegL k θ).comap (psiLevi θ hθ) := by
    rw [LowerUT, Subgroup.closure_le]
    rintro h ⟨c, rfl | rfl | rfl⟩
    · exact le_NegL isRoot_nb3 w0_nb3 (by rw [ht_neg_single']; norm_num) (psi_t10_mem hθ c)
    · exact le_NegL isRoot_nb2 w0_nb2 (by rw [ht_neg_single']; norm_num) (psi_t21_mem hθ c)
    · exact le_NegL isRoot_nb23 w0_nb23 (by
        rw [ht_add', ht_neg_single', ht_neg_single']; norm_num) (psi_t20_mem hθ c)
  exact this hL

theorem psi_upper_mem_PosL {U : SL(3, k)} (hU : U ∈ UpperUT k) : psiLevi θ hθ U ∈ PosL k θ := by
  have : UpperUT k ≤ (PosL k θ).comap (psiLevi θ hθ) := by
    rw [UpperUT, Subgroup.closure_le]
    rintro h ⟨c, rfl | rfl | rfl⟩
    · exact le_PosL isRoot_b3 w0_b3 (by rw [ht_single']; norm_num) (psi_t01_mem hθ c)
    · exact le_PosL isRoot_b2 w0_b2 (by rw [ht_single']; norm_num) (psi_t12_mem hθ c)
    · exact le_PosL isRoot_b32 w0_b32 (by
        rw [ht_add', ht_single', ht_single']; norm_num) (psi_t02_mem hθ c)
  exact this hU

end CFSG.LeanEval.Ore.TwistedE6Core
