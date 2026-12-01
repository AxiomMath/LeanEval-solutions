module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualZeroModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroModulusLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualZeroModulusLoss
open DyadicPoisson NormalizedMinusEstimate ActualZeroModulus

/-- All genuine zero modes in a finite dyadic modulus band, including every
coordinate pattern and both signs, have a fixed polynomial height bound.
No finite-field cancellation hypothesis is used. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d C : ℝ),
      1 ≤ T → T ≤ q → 0 < d → (q:ℝ)/2 ≤ C →
      ∀ n : DyadicSeries.Scale,
      scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*((q:ℝ)^η)^2 →
      argumentScale n C ≤ T^2*(q:ℝ)^η →
      ∀ (s : Finset ℕ) (minus : Bool),
      (∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C) →
      (∀ r ∈ s, ((q*r:ℕ):ℝ) ≤ (q:ℝ)^L) →
      (∑ r ∈ s, mass χ T d n minus r) ≤ K*T^13*(q:ℝ)^ε := by
  classical
  have he : 0 < ε/8 := by positivity
  obtain ⟨Kl,hKl,hl⟩ := ActualZeroModulus.exists_low_bound L hL he he
  obtain ⟨Kh,hKh,hh⟩ := ActualZeroModulus.exists_large_minus_bound he
  obtain ⟨Kd,hKd,hdv⟩ := ZeroModulusLoss.exists_bound hε
  let η : ℝ := min 1 (ε/16)
  refine ⟨η,(Kl+Kh)*Kd,lt_min zero_lt_one (by positivity),min_le_left _ _,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d C hT hTq hd hC n hpair hX s minus hs hcap
  have hq0 : 0 < q := by omega
  have hqR : (0:ℝ) < q := by exact_mod_cast hq0
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  let D : ℝ := (q:ℝ)^(ε/16)
  have hD : 1 ≤ D := Real.one_le_rpow hq1 (by positivity)
  have hD0 : 0 ≤ D := by positivity
  have hsmallD : (q:ℝ)^η ≤ D := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _)
  have hpair' : scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*D^2 := hpair.trans (by gcongr)
  have hX' : argumentScale n C ≤ T^2*D := hX.trans (by gcongr)
  have hnorm (K : ℝ) (hK : 0 ≤ K) (j : ℕ) (hj : j ≤ 13) (u : ℝ) (hu : u ≤ ε/8+ε/8) :
      K*T^j*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^u ≤ K*Kd*T^13*(q:ℝ)^ε := by
    have hdiv := hdv q hq0
    calc
      _ ≤ K*T^j*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8+ε/8) := by gcongr
      _ = K*T^j*(D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8+ε/8)) := by ring
      _ ≤ K*T^13*(Kd*(q:ℝ)^ε) := by gcongr
      _ = _ := by ring
  have hlo (v : Finset ℕ) (hv : v ⊆ s) (sgn : Bool)
      (hsm : sgn=true → ∀ r ∈ v, argumentScale n ((q*r:ℕ):ℝ) < 1) :
      (∑ r ∈ v, mass χ T d n sgn r) ≤ Kl*Kd*T^13*(q:ℝ)^ε := by
    have h := hl q hq2 hq χ hχ T d C D hT hTq hd hD hC n hpair' hX' v sgn
      (fun r hr => hs r (hv hr)) (fun r hr => hcap r (hv hr)) hsm
    exact h.trans (hnorm Kl hKl.le 11 (by norm_num) _ le_rfl)
  cases minus with
  | false =>
    have h := hlo s (by rfl) false (by simp)
    apply h.trans
    have hcoef : Kl*Kd ≤ (Kl+Kh)*Kd := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
  | true =>
    let p : ℕ → Prop := fun r => argumentScale n ((q*r:ℕ):ℝ) < 1
    have h1 := hlo (s.filter p) (Finset.filter_subset _ _) true (by
      intro _ r hr
      exact (Finset.mem_filter.mp hr).2)
    have h2 := hh q hq0 hq χ hχ T d C D hT hd hD hC n hpair' hX' (s.filter (fun r => ¬p r))
      (fun r hr => hs r (Finset.mem_filter.mp hr).1)
      (fun r hr => le_of_not_gt (Finset.mem_filter.mp hr).2)
    have h2' := h2.trans (hnorm Kh hKh.le 13 le_rfl _ (by linarith))
    rw [← Finset.sum_filter_add_sum_filter_not s p (fun r => mass χ T d n true r)]
    nlinarith

end DirichletWeylBound.ActualZeroModulusLoss
