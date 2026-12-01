module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFourierMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailMajorant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicTail
open DyadicTailSummation DyadicTailMajorant DyadicPoisson NormalizedMinusEstimate
open scoped FourierTransform

/-- All frequencies at each positive d and every dyadic index. -/
def fourierMass {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ c : ℝ) (b : Bool) (v : Index) : ℝ :=
  ∑'m,‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ ((v.1+1:ℕ):ℝ) c v.2 b)
    (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖

def termMass {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (b : Bool) (v : Index) : ℝ :=
  ∑'m,‖AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m‖

def primalMass {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (b : Bool) (v : Index) : ℝ :=
  ‖∑m ∈ AdmissibleShortDyadicPoisson.primalWindow v.2,
    AdmissibleShortDyadicPoisson.primal (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m‖

lemma fourier_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ c : ℝ) (b : Bool) (v : Index) :
    0≤fourierMass χ T Δ c b v := tsum_nonneg (fun _ => norm_nonneg _)

lemma term_nonneg {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (b : Bool) (v : Index) : 0≤termMass (r:=r) χ T Δ b v :=
  tsum_nonneg (fun _ => norm_nonneg _)

lemma term_le_fourier {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (b : Bool) (v : Index) :
    termMass (r:=r) χ T Δ b v≤fourierMass χ T Δ ((q*r:ℕ):ℝ) b v := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFourierMass.exists_fourier_sum_bound 1 (by norm_num)
  have hs := (hb q χ T Δ ((v.1+1:ℕ):ℝ) ((q*r:ℕ):ℝ) v.2 hΔ hDT (by positivity)
    (by exact_mod_cast NeZero.pos (q*r)) b).1
  have h := fun m => AdmissibleShortCompleteSumBound.norm_term_le (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m
  exact (hs.of_nonneg_of_le (fun _ => norm_nonneg _) h).tsum_le_tsum h hs

lemma primal_le_term {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (hΔ : 0<Δ) (b : Bool) (v : Index) :
    primalMass (r:=r) χ T Δ b v≤termMass (r:=r) χ T Δ b v := by
  unfold primalMass termMass
  rw [AdmissibleShortDyadicPoisson.finite_poisson χ T hΔ (by positivity) v.2 b]
  exact norm_tsum_le_tsum_norm (AdmissibleShortDyadicPoisson.absolute_summability χ T hΔ (by positivity) v.2 b).2

/-- Arbitrarily small genuine d/dyadic tails, before absorbing any modulus power. -/
theorem exists_fourier_tail (M δ : ℝ) (hM : 0<M) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ c : ℝ),
      1≤Δ → Δ^2≤T → 1≤c → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (tail ((q:ℝ)*T) δ (fourierMass χ T Δ c b)) ∧
      (∑'v,tail ((q:ℝ)*T) δ (fourierMass χ T Δ c b) v)≤C*c^10*((q:ℝ)*T)^(-M) := by
  let β := (M+21)/δ
  have hβ : 0<β := by dsimp [β];positivity
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortFourierMass.exists_coarse_bound (5+β) (by positivity)
  obtain ⟨K,hK,hKb⟩ := DyadicTailMajorant.sum_bound
  refine ⟨K*A,by positivity,?_⟩
  intro q _ χ T Δ c hΔ hDT hc hQ b
  have hQ0 : 0<(q:ℝ)*T := by linarith
  obtain ⟨hs,hh⟩ := hKb ((q:ℝ)*T) δ β (A*((q:ℝ)*T)^6*c^10) hQ0 hβ (by positivity)
    (fourierMass χ T Δ c b) (fourier_nonneg χ T Δ c b) (fun v => by
      have h := hAb q χ T Δ ((v.1+1:ℕ):ℝ) c v.2 hΔ hDT (by positivity) hc hQ b
      exact h)
  refine ⟨hs,hh.trans_eq ?_⟩
  have he : (6:ℝ)+(15-δ*β)=-M := by dsimp [β];field_simp;ring
  calc
    K*(A*((q:ℝ)*T)^6*c^10)*((q:ℝ)*T)^(15-δ*β) =
      (K*A)*c^10*(((q:ℝ)*T)^(6:ℝ)*((q:ℝ)*T)^(15-δ*β)) := by rw [Real.rpow_ofNat];ring
    _ = _ := by rw [←Real.rpow_add hQ0,he]

/-- Actual complete Poisson mass, including its original reciprocal modulus. -/
theorem exists_term_tail (M δ : ℝ) (hM : 0<M) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (tail ((q:ℝ)*T) δ (termMass (r:=r) χ T Δ b)) ∧
      (∑'v,tail ((q:ℝ)*T) δ (termMass (r:=r) χ T Δ b) v)≤
        C*((q*r:ℕ):ℝ)^10*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_tail M δ hM hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ b
  obtain ⟨hs,hh⟩ := hb q χ T Δ ((q*r:ℕ):ℝ) hΔ hDT (by exact_mod_cast (NeZero.one_le : 1≤q*r)) hQ b
  exact transfer (term_nonneg χ T Δ b) (term_le_fourier χ T Δ hΔ hDT b) hs hh

/-- Exact original finite primal contribution has the same absolutely summable tail. -/
theorem exists_primal_tail (M δ : ℝ) (hM : 0<M) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (tail ((q:ℝ)*T) δ (primalMass (r:=r) χ T Δ b)) ∧
      (∑'v,tail ((q:ℝ)*T) δ (primalMass (r:=r) χ T Δ b) v)≤
        C*((q*r:ℕ):ℝ)^10*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_term_tail M δ hM hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ hΔ hDT hQ b
  exact transfer (fun v => norm_nonneg _) (primal_le_term χ T Δ (by linarith) b) hs hh

end DirichletWeylBound.AdmissibleShortDyadicTail
