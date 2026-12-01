module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviThm

/-!
# Route P, ²E₆ Levi: `NegL = A₁⁻ · ψ(LowerUT)`, `PosL = A₁⁺ · ψ(UpperUT)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem neg_classify : ∀ β : Fin (Tag.rank .F4) → ℤ, IsRoot .F4 β →
    β ⟨1, by decide⟩ = 0 → ht β < 0 →
    β = -Pi.single (nf 0) 1 ∨ β = -Pi.single (nf 2) 1 ∨ β = -Pi.single (nf 3) 1 ∨
      β = -Pi.single (nf 2) 1 + -Pi.single (nf 3) 1 := by
  rw [forall_f4]; decide +kernel

theorem pos_classify : ∀ β : Fin (Tag.rank .F4) → ℤ, IsRoot .F4 β →
    β ⟨1, by decide⟩ = 0 → 0 < ht β →
    β = Pi.single (nf 0) 1 ∨ β = Pi.single (nf 2) 1 ∨ β = Pi.single (nf 3) 1 ∨
      β = Pi.single (nf 3) 1 + Pi.single (nf 2) 1 := by
  rw [forall_f4]; decide +kernel

theorem commSign_sq (α β : Fin (Tag.rank .E6) → ℤ) :
    (e6Data_valid.commSign k α β : k) * (e6Data_valid.commSign k α β : k) = 1 := by
  rcases e6Data_valid.commSign_eq_one_or k α β with h | h <;> rw [h] <;> simp

theorem nb3_le_lower : twistedRootGroup k θ (-Pi.single (nf 3) 1) ≤
    (LowerUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form (isRoot_neg_single _ (nd 0))
    (hne_rho_neg_single _ (by rw [rhoPerm_nd0]; decide)) (by rw [map_neg, proj_nd0]) hg
  refine ⟨tv 1 0 (by decide) c, Subgroup.subset_closure ⟨c, Or.inl rfl⟩, Subtype.ext ?_⟩
  rw [psi_t10, hc, TwistedE6.rho_neg_single, rhoPerm_nd0, twistSign_neg_single, Int.cast_one,
    one_mul]

theorem nb2_le_lower : twistedRootGroup k θ (-Pi.single (nf 2) 1) ≤
    (LowerUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form (isRoot_neg_single _ (nd 2))
    (hne_rho_neg_single _ (by rw [rhoPerm_nd2]; decide)) (by rw [map_neg, proj_nd2]) hg
  refine ⟨tv 2 1 (by decide) c, Subgroup.subset_closure ⟨c, Or.inr (Or.inl rfl)⟩, Subtype.ext ?_⟩
  rw [psi_t21, hc, TwistedE6.rho_neg_single, rhoPerm_nd2, twistSign_neg_single, Int.cast_one,
    one_mul]

theorem nb23_le_lower : twistedRootGroup k θ (-Pi.single (nf 2) 1 + -Pi.single (nf 3) 1) ≤
    (LowerUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form isRoot_negAC rho_negAC_ne proj_negAC hg
  have hN := commSign_sq (k := k) (-Pi.single nC 1) (-Pi.single nA 1)
  refine ⟨tv 2 0 (by decide) ((e6Data_valid.commSign k (-Pi.single nC 1) (-Pi.single nA 1) : k) * c),
    Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl)⟩, Subtype.ext ?_⟩
  rw [psi_t20_val, hc, mul_one, ← mul_assoc, hN, one_mul]

theorem b3_le_upper : twistedRootGroup k θ (Pi.single (nf 3) 1) ≤ (UpperUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form (.basis (nd 0))
    (hne_rho_single _ (by rw [rhoPerm_nd0]; decide)) proj_nd0 hg
  refine ⟨tv 0 1 (by decide) c, Subgroup.subset_closure ⟨c, Or.inl rfl⟩, Subtype.ext ?_⟩
  rw [psi_t01, hc, TwistedE6.rho_single, rhoPerm_nd0, twistSign_single, Int.cast_one, one_mul]

theorem b2_le_upper : twistedRootGroup k θ (Pi.single (nf 2) 1) ≤ (UpperUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form (.basis (nd 2))
    (hne_rho_single _ (by rw [rhoPerm_nd2]; decide)) proj_nd2 hg
  refine ⟨tv 1 2 (by decide) c, Subgroup.subset_closure ⟨c, Or.inr (Or.inl rfl)⟩, Subtype.ext ?_⟩
  rw [psi_t12, hc, TwistedE6.rho_single, rhoPerm_nd2, twistSign_single, Int.cast_one, one_mul]

theorem b32_le_upper : twistedRootGroup k θ (Pi.single (nf 3) 1 + Pi.single (nf 2) 1) ≤
    (UpperUT k).map (psiLevi θ hθ) := by
  intro g hg
  obtain ⟨c, hc⟩ := pair_form isRoot_posAC rho_posAC_ne proj_posAC hg
  have hN := commSign_sq (k := k) (Pi.single nA 1) (Pi.single nC 1)
  refine ⟨tv 0 2 (by decide) ((e6Data_valid.commSign k (Pi.single nA 1) (Pi.single nC 1) : k) * c),
    Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl)⟩, Subtype.ext ?_⟩
  rw [psi_t02_val, hc, mul_one, ← mul_assoc, hN, one_mul]

theorem NegL_le_sup : NegL k θ ≤
    twistedRootGroup k θ (-Pi.single (nf 0) 1) ⊔ (LowerUT k).map (psiLevi θ hθ) :=
  iSup₂_le fun β hβ => by
    have hr := (mem_roots_iff k θ).1 hβ.1
    rcases neg_classify β hr hβ.2.1 hβ.2.2 with rfl | rfl | rfl | rfl
    · exact le_sup_left
    · exact (nb2_le_lower hθ).trans le_sup_right
    · exact (nb3_le_lower hθ).trans le_sup_right
    · exact (nb23_le_lower hθ).trans le_sup_right

theorem PosL_le_sup : PosL k θ ≤
    twistedRootGroup k θ (Pi.single (nf 0) 1) ⊔ (UpperUT k).map (psiLevi θ hθ) :=
  iSup₂_le fun β hβ => by
    have hr := (mem_roots_iff k θ).1 hβ.1
    rcases pos_classify β hr hβ.2.1 hβ.2.2 with rfl | rfl | rfl | rfl
    · exact le_sup_left
    · exact (b2_le_upper hθ).trans le_sup_right
    · exact (b3_le_upper hθ).trans le_sup_right
    · exact (b32_le_upper hθ).trans le_sup_right

theorem A1_conj_fixed {s : ℤ} (hs : s = 1 ∨ s = -1) (H : Subgroup SL(3, k))
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ (s • Pi.single (nf 0) 1)) :
    ∀ m ∈ H.map (psiLevi θ hθ), x * m * x⁻¹ = m := by
  rintro _ ⟨L, -, rfl⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact (commute_psi_A1 hθ hs hx L).eq

theorem A1_le_normalizer {s : ℤ} (hs : s = 1 ∨ s = -1) (H : Subgroup SL(3, k)) :
    twistedRootGroup k θ (s • Pi.single (nf 0) 1) ≤
      Subgroup.normalizer (H.map (psiLevi θ hθ) : Set (fixedGroup k θ)) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro m
  constructor
  · intro h
    rw [A1_conj_fixed hθ hs H hx m h]; exact h
  · intro h
    have := A1_conj_fixed hθ hs H (inv_mem hx) _ h
    have e : x⁻¹ * (x * m * x⁻¹) * x⁻¹⁻¹ = m := by group
    rw [e] at this
    rw [this]; exact h

theorem negL_decomp {v : fixedGroup k θ} (hv : v ∈ NegL k θ) :
    ∃ x ∈ twistedRootGroup k θ (-Pi.single (nf 0) 1), ∃ L ∈ LowerUT k, v = x * psiLevi θ hθ L := by
  have hn : twistedRootGroup k θ (-Pi.single (nf 0) 1) ≤
      Subgroup.normalizer ((LowerUT k).map (psiLevi θ hθ) : Set (fixedGroup k θ)) := by
    have := A1_le_normalizer hθ (Or.inr rfl) (LowerUT k)
    rwa [neg_one_smul] at this
  obtain ⟨x, hx, m, ⟨L, hL, rfl⟩, rfl⟩ := exists_mul_of_normalizer hn v (NegL_le_sup hθ hv)
  exact ⟨x, hx, L, hL, rfl⟩

theorem posL_decomp {u : fixedGroup k θ} (hu : u ∈ PosL k θ) :
    ∃ x ∈ twistedRootGroup k θ (Pi.single (nf 0) 1), ∃ U ∈ UpperUT k, u = x * psiLevi θ hθ U := by
  have hn : twistedRootGroup k θ (Pi.single (nf 0) 1) ≤
      Subgroup.normalizer ((UpperUT k).map (psiLevi θ hθ) : Set (fixedGroup k θ)) := by
    have := A1_le_normalizer hθ (Or.inl rfl) (UpperUT k)
    rwa [one_smul] at this
  obtain ⟨x, hx, m, ⟨U, hU, rfl⟩, rfl⟩ := exists_mul_of_normalizer hn u (PosL_le_sup hθ hu)
  exact ⟨x, hx, U, hU, rfl⟩

end CFSG.LeanEval.Ore.TwistedE6Core
