module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTileDecayPairing
open Matrix UpperHalfPlane Set MeasureTheory
open HyperbolicQuotient TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open CuspCompactCore
open scoped MatrixGroups

/-- Polynomial height growth on every actual integral cusp tile. -/
def PolynomialGrowth (G : ℍ → ℂ) (k : ℕ) : Prop :=
  ∀ σ : SL(2,ℤ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im →
    ‖G (σ • z)‖ ≤ C*z.im^k

lemma tile_bound (F G : ℍ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (σ : SL(2,ℤ)) {A b Y C : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hC : 0 ≤ C) (k : ℕ)
    (hdecay : ∀ z : ℍ, Y ≤ z.im → ‖F (σ • z)‖ ≤ A*Real.exp (-b*z.im))
    (hpoly : ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im → ‖G (σ • z)‖ ≤ C*z.im^k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ ModularGroup.fd, ‖star (F (σ • z))*G (σ • z)‖ ≤ B := by
  let H := max 1 Y
  have hc : Continuous (fun z : ℍ => star (F (σ • z))*G (σ • z)) :=
    (hF.comp (continuous_const_smul (σ : GL (Fin 2) ℝ))).star.mul
      (hG.comp (continuous_const_smul (σ : GL (Fin 2) ℝ)))
  obtain ⟨D,hD⟩ := ((truncated_compact H).image hc.norm).bddAbove
  refine ⟨max D 0 + A*C*((k.factorial:ℝ)/b^k),by positivity,?_⟩
  intro z hz
  by_cases hzH : z.im ≤ H
  · exact (hD ⟨z,⟨hz,hzH⟩,rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  · have hy : 1 ≤ z.im := (le_max_left 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    have hY : Y ≤ z.im := (le_max_right 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    rw [norm_mul,norm_star]
    calc
      _ ≤ (A*Real.exp (-b*z.im))*(C*z.im^k) :=
        mul_le_mul (hdecay z hY) (hpoly z hz.2 hy) (norm_nonneg _) (by positivity)
      _ = A*C*(z.im^k*Real.exp (-b*z.im)) := by ring
      _ ≤ A*C*((k.factorial:ℝ)/b^k) := mul_le_mul_of_nonneg_left
        (TernaryThetaCuspPairing.polynomial_exp_bound hb k z.im_pos.le) (mul_nonneg hA hC)
      _ ≤ _ := le_add_of_nonneg_left (le_max_right _ _)

lemma domain_bound (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hdecay : AllCuspDecay F) (k : ℕ) (hpoly : PolynomialGrowth G k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ domain N, ‖star (F z)*G z‖ ≤ B := by
  let : Fintype (EffectiveModular ⧸ group N) := Fintype.ofFinite _
  have hi (i : EffectiveModular ⧸ group N) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ ModularGroup.fd, ‖star (F (tileMatrix N i • z))*G (tileMatrix N i • z)‖ ≤ B := by
    obtain ⟨A,hA,b,hb,Y,hd⟩ := hdecay (tileMatrix N i)
    obtain ⟨C,hC,hp⟩ := hpoly (tileMatrix N i)
    exact tile_bound F G hF hG _ hA hb hC k hd hp
  choose B hB hb using hi
  refine ⟨∑ i,B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
  simpa only [tileMatrix_smul] using (hb i w (ModularGroup.fdo_subset_fd hw)).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

lemma integrable (N : ℕ) [NeZero N] (F G : ℍ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hdecay : AllCuspDecay F) (k : ℕ) (hpoly : PolynomialGrowth G k) :
    Integrable (fun z => star (F z)*G z) (volume.restrict (domain N)) := by
  obtain ⟨B,hB,h⟩ := domain_bound N F G hF hG hdecay k hpoly
  apply (integrableOn_const (volume_lt_top N).ne (C:=B)).mono' (hF.star.mul hG).aestronglyMeasurable
  exact (ae_restrict_mem (measurableSet_domain N)).mono (fun z hz => h z hz)

end DirichletWeylBound.FiniteTileDecayPairing
