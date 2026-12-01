module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroNarrow
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalHalflineNumerology

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalSmallUNarrow
open Real DyadicTailSummation DyadicPoisson

/-- The true AFE predicate supplies the product bound with the exact d-square factor. -/
lemma volume_bound {Q ρ : ℝ} (hQ : 0<Q) {v : Index}
    (hv : v∈AdmissibleShortZeroNarrow.indices Q ρ) :
    (∏i,scales v.2 i)≤Q^(3+2*ρ) := by
  classical
  have hn := (Finset.mem_filter.mp hv).2
  have h1 : scales v.2 0≤Q^(1+ρ) := by
    have h := not_lt.mp (not_or.mp hn).1
    simpa [DyadicTailMajorant.bad,DyadicTailDecay.outside,scales,DyadicPoisson.indices] using h
  have h2 : ((v.1+1:ℕ):ℝ)^2*scales v.2 1*scales v.2 2≤Q^(2+ρ) := by
    have h := not_lt.mp (not_or.mp hn).2
    simpa [DyadicTailMajorant.bad,DyadicTailDecay.outside,scales,DyadicPoisson.indices] using h
  have hd : (1:ℝ)≤((v.1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v.1)
  have hd2 : (1:ℝ)≤((v.1+1:ℕ):ℝ)^2 := by nlinarith
  have hpair : scales v.2 1*scales v.2 2≤Q^(2+ρ) := by
    have hp := mul_pos (scales_pos v.2 1) (scales_pos v.2 2)
    nlinarith
  rw [Fin.prod_univ_three]
  calc
    _ ≤ Q^(1+ρ)*Q^(2+ρ) := by
      rw [mul_assoc]
      exact mul_le_mul h1 hpair (mul_pos (scales_pos v.2 1) (scales_pos v.2 2)).le (by positivity)
    _ = _ := by rw [←Real.rpow_add hQ];congr 1;ring

/-- Stationary frequency product and physical small-U give the narrow MC range.
The retained predicate is genuine not-bad(Q,rho), not the coarse good(Q) box. -/
lemma stationary_volume_bound {q : ℕ} [NeZero q] {T Δ ρ C : ℝ}
    (hT : 0<T) (hΔ : 0<Δ) (hDT : Δ≤T) (hC : 0<C) {v : Index}
    (hv : v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ)
    (hsmall : T^2≤sqrt (∏i,scales v.2 i)/C) :
    (∏i,sqrt (∏j,scales v.2 j)/scales v.2 i)*C≤
      (q:ℝ)^3*T^2/Δ*(((q:ℝ)*T)^ρ)^2 := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hp : 0<∏i,scales v.2 i := Finset.prod_pos (fun i _=>scales_pos v.2 i)
  have hs : 0<sqrt (∏i,scales v.2 i) := Real.sqrt_pos.mpr hp
  have hvb := volume_bound (mul_pos hq hT) hv
  have he : ((q:ℝ)*T)^(3+2*ρ)=(q:ℝ)^3*T^3*(((q:ℝ)*T)^ρ)^2 := by
    rw [Real.rpow_add (mul_pos hq hT),show 2*ρ=ρ*2 by ring,Real.rpow_mul (mul_pos hq hT).le]
    norm_num only [Real.rpow_ofNat]
    ring
  rw [he] at hvb
  have hsc : T^2*C≤sqrt (∏i,scales v.2 i) := (le_div_iff₀ hC).mp hsmall
  have hdc : Δ*T*C≤sqrt (∏i,scales v.2 i) := by nlinarith
  rw [PrincipalHalflineNumerology.frequency_product _ (scales_pos v.2)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hΔ).mpr
  have hsq := Real.sq_sqrt hp.le
  have hmul := mul_le_mul_of_nonneg_left hdc hs.le
  have hfinal : sqrt (∏i,scales v.2 i)*C*Δ*T≤(q:ℝ)^3*T^3*(((q:ℝ)*T)^ρ)^2 := by nlinarith
  apply (mul_le_mul_iff_left₀ hT).mp
  nlinarith [hfinal]

end DirichletWeylBound.PrincipalSmallUNarrow
