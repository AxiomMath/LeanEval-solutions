module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalModulusPowers

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.ShortModulusScalar
open PositivePowerLattice

/-- Retain the extra reciprocal outer d before weakening to a summable product. -/
lemma majorant {q d r p : ℝ} (hq : 1≤q) (hd : 1≤d) (hr : 0<r) (hp : 0≤p) :
    q^6/d^5*p/(q*r)^(3/2:ℝ)≤q^6*(r^(-3/2:ℝ)*(d^(-7/4:ℝ)*p)) := by
  apply le_trans _ (NaturalModulusPowers.majorant hq hd hr hp)
  have h : d^4≤d^5 := pow_le_pow_right₀ hd (by norm_num)
  gcongr

/-- All polynomial losses fit Q^16 when Q=qT, including Delta. -/
lemma parameter_bound {q T Δ : ℝ} (hq : 1≤q) (hΔ : 1≤Δ) (hDT : Δ≤T) :
    Δ*T^9*q^6≤(q*T)^16 := by
  have hT : 1≤T := hΔ.trans hDT
  have hTQ : T≤q*T := le_mul_of_one_le_left (by linarith) hq
  have hqQ : q≤q*T := le_mul_of_one_le_right (by linarith) hT
  calc
    _ ≤ (q*T)*(q*T)^9*(q*T)^6 := by gcongr;exact hDT.trans hTQ
    _ = _ := by ring

/-- Explicit cutoff exponent giving every integral power saving. -/
@[expose] def cutoffExponent (M : ℕ) : ℕ := 4*M+65

lemma modulus_gt {Q q r : ℝ} (hQ : 1≤Q) (hq : 0<q) (hqQ : q≤Q) (M : ℕ)
    (hc : Q^cutoffExponent M<q*r) : Q^(4*M+64)<r := by
  have hr : 0<r := by
    have h := lt_trans (pow_pos (zero_lt_one.trans_le hQ) _) hc
    exact (mul_pos_iff.mp h).resolve_right (by intro h;linarith [h.1]) |>.2
  have hp : Q*Q^(4*M+64)=Q^cutoffExponent M := by
    rw [cutoffExponent,show 4*M+65=(4*M+64)+1 by omega,pow_succ];ring
  have h : Q*Q^(4*M+64)<Q*r := hp.trans_lt (hc.trans_le (mul_le_mul_of_nonneg_right hqQ hr.le))
  exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hQ)).mp h

lemma saving {Q : ℝ} (hQ : 1≤Q) (M : ℕ) :
    Q^16*(Q^(4*M+64))^(-1/4:ℝ)=Q^(-(M:ℝ)) := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  rw [←Real.rpow_natCast Q 16,←Real.rpow_natCast Q (4*M+64),←Real.rpow_mul hQ0.le,←Real.rpow_add hQ0]
  congr 1
  push_cast
  ring

/-- Literal cutoff c=qr>Q^L, with a norm bound over all five independent positive indices. -/
theorem norm_literal_tail {H Q q : ℝ} (hH : 0≤H) (hQ : 1≤Q) (hq : 0<q) (hqQ : q≤Q)
    (M : ℕ) (f : Index→ℂ) (hf : ∀v,‖f v‖≤H*Q^16*weight (3/2) (7/4) v) :
    Summable (fun v => ‖if Q^cutoffExponent M<q*(v.1:ℝ) then f v else 0‖) ∧
    (∑'v,‖if Q^cutoffExponent M<q*(v.1:ℝ) then f v else 0‖)≤
      H*(∑'v,weight (5/4) (7/4) v)*Q^(-(M:ℝ)) := by
  let A := H*(Q^16*(Q^(4*M+64))^(-1/4:ℝ))
  have hm := (summable_weight (by norm_num : (1:ℝ)<5/4) (by norm_num : (1:ℝ)<7/4)).mul_left A
  have hbound (v : Index) : ‖if Q^cutoffExponent M<q*(v.1:ℝ) then f v else 0‖≤A*weight (5/4) (7/4) v := by
    split_ifs with hv
    · have ht := weight_tail (a:=5/4) (b:=7/4) (δ:=1/4)
        (pow_pos (zero_lt_one.trans_le hQ) (4*M+64)) (by norm_num) (modulus_gt hQ hq hqQ M hv)
      norm_num only [show (5/4:ℝ)+1/4=3/2 by norm_num,neg_div] at ht
      exact (hf v).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by dsimp [A];ring))
    · simp only [norm_zero]
      exact mul_nonneg (by dsimp [A];positivity) (weight_pos _ _ _).le
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑'v,A*weight (5/4) (7/4) v := hs.tsum_le_tsum hbound hm
    _ = A*(∑'v,weight (5/4) (7/4) v) := tsum_mul_left
    _ = _ := by dsimp [A];rw [saving hQ M];ring

end DirichletWeylBound.ShortModulusScalar
