module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTileUniformPairing
open Matrix UpperHalfPlane Set MeasureTheory
open HyperbolicQuotient TernaryThetaPrincipalDomain TernaryThetaDomainPairing CuspCompactCore
open scoped MatrixGroups
variable {P : Type*}

/-- Uniform parameter families require a compact source bound and a uniform cusp polynomial bound, not compactness of the parameter set. -/
lemma tile_bound (F : ℍ → ℂ) (hF : Continuous F) (G : P → ℍ → ℝ) (s : Set P)
    (hcompact : ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p ∈ s, G p z ≤ C)
    (σ : SL(2,ℤ)) {A b Y C : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hC : 0 ≤ C) (k : ℕ)
    (hd : ∀ z : ℍ, Y ≤ z.im → ‖F (σ • z)‖ ≤ A*Real.exp (-b*z.im))
    (hg : ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im → ∀ p ∈ s, G p (σ • z) ≤ C*z.im^k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ ModularGroup.fd, ∀ p ∈ s, ‖F (σ • z)‖*G p (σ • z) ≤ B := by
  let H := max 1 Y
  have hσ : Continuous (fun z : ℍ => σ • z) := continuous_const_smul (σ : GL (Fin 2) ℝ)
  obtain ⟨D,hD,hgD⟩ := hcompact _ ((truncated_compact H).image hσ)
  obtain ⟨E,hE⟩ := (((truncated_compact H).image hσ).image hF.norm).bddAbove
  refine ⟨max E 0 * D + A*C*((k.factorial:ℝ)/b^k),by positivity,?_⟩
  intro z hz p hp
  by_cases hzH : z.im ≤ H
  · have hm : σ • z ∈ (fun z : ℍ => σ • z) '' truncated H := ⟨z,⟨hz,hzH⟩,rfl⟩
    have he := hE ⟨σ • z,hm,rfl⟩
    calc
      _ ≤ ‖F (σ • z)‖ * D := mul_le_mul_of_nonneg_left (hgD _ hm p hp) (norm_nonneg _)
      _ ≤ max E 0 * D := mul_le_mul_of_nonneg_right (he.trans (le_max_left _ _)) hD
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hy : 1 ≤ z.im := (le_max_left 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    have hY : Y ≤ z.im := (le_max_right 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    calc
      _ ≤ ‖F (σ • z)‖ * (C*z.im^k) :=
        mul_le_mul_of_nonneg_left (hg z hz.2 hy p hp) (norm_nonneg _)
      _ ≤ (A*Real.exp (-b*z.im))*(C*z.im^k) :=
        mul_le_mul_of_nonneg_right (hd z hY) (by positivity)
      _ = A*C*(z.im^k*Real.exp (-b*z.im)) := by ring
      _ ≤ A*C*((k.factorial:ℝ)/b^k) := mul_le_mul_of_nonneg_left
        (TernaryThetaCuspPairing.polynomial_exp_bound hb k z.im_pos.le) (mul_nonneg hA hC)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

lemma domain_bound (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (G : P → ℍ → ℝ) (s : Set P)
    (hcompact : ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p ∈ s, G p z ≤ C)
    (k : ℕ) (hg : ∀ σ : SL(2,ℤ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im → ∀ p ∈ s, G p (σ • z) ≤ C*z.im^k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ domain N, ∀ p ∈ s, ‖F z‖*G p z ≤ B := by
  let : Fintype (EffectiveModular ⧸ group N) := Fintype.ofFinite _
  have hi (i : EffectiveModular ⧸ group N) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ ModularGroup.fd, ∀ p ∈ s, ‖F (tileMatrix N i • z)‖*G p (tileMatrix N i • z) ≤ B := by
    obtain ⟨A,hA,b,hb,Y,h⟩ := hd (tileMatrix N i)
    obtain ⟨C,hC,hg⟩ := hg (tileMatrix N i)
    exact tile_bound F hF G s hcompact _ hA hb hC k h hg
  choose B hB hb using hi
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro z hz p hp
  obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
  simpa only [tileMatrix_smul] using (hb i w (ModularGroup.fdo_subset_fd hw) p hp).trans
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i))

end DirichletWeylBound.FiniteTileUniformPairing
