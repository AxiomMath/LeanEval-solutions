module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.QuadraticSubexponentialBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Reserving a power-saving loss in quadratic short sums

Bookkeeping lemmas showing that a binomial-type bound on short quadratic character sums leaves room for a loss `q^(δ·deg)`, in both long and short ranges (`quadratic_primitive_reserved_binomial_bound`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial
variable {F : Type*} [Field F] [Fintype F]

/-- A numerical binomial estimate preserves the explicit conductor-degree loss. -/
theorem quadratic_short_loss_of_binomial_bound {δ C α : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree)
    (hnum : ((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) ≤
      (Nat.card F : ℝ)^α) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+α) := by
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  apply (hbound E hE hs χ hχ hne a t ht).trans
  calc
    _ = (C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)))*
        (((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2)) := by ring
    _ ≤ (C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)))*(Nat.card F : ℝ)^α :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hq]

/-- The long-interval clause retains an arbitrarily small degree loss. -/
theorem quadratic_short_loss_bound_long {δ C : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    {η β : ℝ} (hη : 0 < η)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree) (hmt : η*(E.natDegree : ℝ) ≤ t) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(t : ℝ)) := by
  apply quadratic_short_loss_of_binomial_bound hC hbound E hE hs χ hχ hne a t ht
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  · have hq : (1 : ℝ) < Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.one_lt_card
    exact binomial_character_bound hq hη E.natDegree t htpos hmt hscale

/-- The shorter-interval clause uses the admissible length T in its saved exponent. -/
theorem quadratic_short_loss_bound_short {δ C : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (ht : t ≤ E.natDegree)
    (htm : (t : ℝ) ≤ η*(E.natDegree : ℝ)) (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(T : ℝ)) := by
  have hq : (1 : ℝ) < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card
  exact quadratic_short_loss_of_binomial_bound hC hbound E hE hs χ hχ hne a t ht
    (short_interval_binomial_character_bound hq hη hη1 E.natDegree t T htm hmT hscale)

/-- Both numerical clauses under the original Corollary 2.7 scale assumption. -/
theorem quadratic_short_loss_corollary {δ C : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) :
    (∀ t : ℕ, t ≤ E.natDegree → η*(E.natDegree : ℝ) ≤ t →
      ‖quadraticShortCharacterSum F E χ a t‖ ≤
        C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(t : ℝ))) ∧
    (∀ t T : ℕ, t ≤ E.natDegree → (t : ℝ) ≤ η*(E.natDegree : ℝ) →
      η*(E.natDegree : ℝ) ≤ T → ‖quadraticShortCharacterSum F E χ a t‖ ≤
        C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(T : ℝ))) := by
  exact ⟨fun t ht hmt => quadratic_short_loss_bound_long hC hbound hη hscale
    E hE hs χ hχ hne a t ht hmt,
    fun t T ht htm hmT => quadratic_short_loss_bound_short hC hbound hη hη1 hscale
      E hE hs χ hχ hne a t T ht htm hmT⟩

/-- A single admissible T controls every shorter interval, with the same degree loss. -/
theorem quadratic_short_loss_bound_of_le {δ C : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (ht : t ≤ E.natDegree) (htT : t ≤ T)
    (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(T : ℝ)) := by
  by_cases htm : (t : ℝ) ≤ η*(E.natDegree : ℝ)
  · exact quadratic_short_loss_bound_short hC hbound hη hη1 hscale
      E hE hs χ hχ hne a t T ht htm hmT
  · apply (quadratic_short_loss_bound_long hC hbound hη hscale
      E hE hs χ hχ hne a t ht (le_of_not_ge htm)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos (α := F))
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T by exact_mod_cast htT)
        (show 0 ≤ 1-β by linarith))

/-- Complete orthogonality extends the bound to every interval length, including
zero-degree moduli. This is the form needed after affine residue restriction. -/
theorem quadratic_short_loss_bound_of_le_all {δ C : ℝ} (hC : 0 ≤ C)
    (hbound : QuadraticShortBoundWithLoss F δ C)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (htT : t ≤ T) (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      C*(Nat.card F : ℝ)^(δ*(E.natDegree : ℝ)+(1-β)*(T : ℝ)) := by
  by_cases ht : t ≤ E.natDegree
  · exact quadratic_short_loss_bound_of_le hC hbound hη hη1 hβ hscale
      E hE hs χ hχ hne a t T ht htT hmT
  · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le E hE χ hne a t (by omega), norm_zero]
    positivity

/-- An explicit positive reserve works even when L=0. -/
theorem degree_loss_reserve {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) :
    0 < β/(2*(L+1)) ∧ ∀ m d : ℕ, (m : ℝ) ≤ L*(d : ℝ) →
      (β/(2*(L+1)))*(m : ℝ) ≤ β*(d : ℝ)/2 := by
  have hden : 0 < 2*(L+1) := by positivity
  have hδ : 0 < β/(2*(L+1)) := div_pos hβ hden
  refine ⟨hδ,fun m d hmd => ?_⟩
  have hδL : β/(2*(L+1))*L ≤ β/2 := by
    calc
      β/(2*(L+1))*L = (β*L)/(2*(L+1)) := by ring
      _ ≤ β/2 := (div_le_iff₀ hden).mpr (by nlinarith)
  calc
    β/(2*(L+1))*(m : ℝ) ≤ β/(2*(L+1))*(L*(d : ℝ)) :=
      mul_le_mul_of_nonneg_left hmd hδ.le
    _ = (β/(2*(L+1))*L)*(d : ℝ) := by ring
    _ ≤ (β/2)*(d : ℝ) := mul_le_mul_of_nonneg_right hδL (Nat.cast_nonneg d)
    _ = _ := by ring

/-- Constants are chosen before all data, and half of any preexisting binomial
saving survives a linearly bounded modulus degree. -/
theorem quadratic_primitive_reserved_binomial_bound {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ QuadraticShortBoundWithLoss F δ C ∧
      ∀ (E : F[X]) (_hE : E.Monic) (_hs : Squarefree E)
        (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
        ∀ (a : F[X]) (t d : ℕ) (γ : ℝ), t ≤ E.natDegree →
          (E.natDegree : ℝ) ≤ L*(d : ℝ) →
          ((E.natDegree-1).choose t : ℝ)*(Nat.card F : ℝ)^((t : ℝ)/2) ≤
            (Nat.card F : ℝ)^(γ*(d : ℝ)-β*(d : ℝ)) →
          ‖quadraticShortCharacterSum F E χ a t‖ ≤
            C*(Nat.card F : ℝ)^(γ*(d : ℝ)-β*(d : ℝ)/2) := by
  obtain ⟨hδ,hreserve⟩ := degree_loss_reserve hL hβ
  obtain ⟨C,hC,hall⟩ := quadratic_subexponential_bound_of_primitive hA hbound hF _ hδ
  refine ⟨_,hδ,C,hC,hall,fun E hE hs χ hχ hne a t d γ ht hdeg hnum => ?_⟩
  apply (quadratic_short_loss_of_binomial_bound hC.le hall E hE hs χ hχ hne a t ht hnum).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos (α := F))
  have hr := hreserve E.natDegree d hdeg
  linarith

/-- Under the unchanged numerical scale, choosing the degree loss before all
characters preserves half the saving for every t≤ T with deg(E)≤ L*T. -/
theorem quadratic_primitive_reserved_numeric_bound {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    {L η β : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hη1 : η ≤ 1)
    (hβ : 0 < β) (hβhalf : β < 1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β)) :
    ∃ C : ℝ, 0 < C ∧ QuadraticShortBoundWithLoss F (β/(2*(L+1))) C ∧
      ∀ (E : F[X]) (_hE : E.Monic) (_hs : Squarefree E)
        (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
        ∀ (a : F[X]) (t T : ℕ), t ≤ T →
          η*(E.natDegree : ℝ) ≤ T → (E.natDegree : ℝ) ≤ L*(T : ℝ) →
          ‖quadraticShortCharacterSum F E χ a t‖ ≤
            C*(Nat.card F : ℝ)^((1-β/2)*(T : ℝ)) := by
  obtain ⟨hδ,hreserve⟩ := degree_loss_reserve hL hβ
  obtain ⟨C,hC,hall⟩ := quadratic_subexponential_bound_of_primitive hA hbound hF _ hδ
  refine ⟨C,hC,hall,fun E hE hs χ hχ hne a t T htT hmT hdeg => ?_⟩
  apply (quadratic_short_loss_bound_of_le_all hC.le hall hη hη1 hβhalf hscale
    E hE hs χ hχ hne a t T htT hmT).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos (α := F))
  have hr := hreserve E.natDegree T hdeg
  nlinarith

/-- The admissibility condition itself supplies the linear degree bound. Thus
one constant before all character data gives the numerical corollary with half
the original positive saving and no additional field-size assumption. -/
theorem quadratic_primitive_corollary_with_reserve {A : ℝ} (hA : 1 ≤ A)
    (hbound : PrimitiveQuadraticShortBound F A) (hF : ringChar F ≠ 2)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : 0 < β) (hβhalf : β < 1/2)
    (hscale : Real.exp 1/η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : F[X]), E.Monic → Squarefree E →
      ∀ (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ), χ.IsQuadratic → χ ≠ 1 →
      ∀ (a : F[X]) (t T : ℕ), t ≤ T → η*(E.natDegree : ℝ) ≤ T →
        ‖quadraticShortCharacterSum F E χ a t‖ ≤
          C*(Nat.card F : ℝ)^((1-β/2)*(T : ℝ)) := by
  obtain ⟨C,hC,_hall,hnum⟩ := quadratic_primitive_reserved_numeric_bound hA hbound hF
    (L := 1/η) (by positivity) hη hη1 hβ hβhalf hscale
  refine ⟨C,hC,fun E hE hs χ hχ hne a t T htT hmT => ?_⟩
  apply hnum E hE hs χ hχ hne a t T htT hmT
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using hmT)

end
end ChowlaAndTwinPrimeOverFqT
