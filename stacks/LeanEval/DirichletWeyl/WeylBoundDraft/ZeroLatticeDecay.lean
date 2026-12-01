module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroPlusLargeRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
open scoped FourierTransform
namespace DirichletWeylBound.ZeroLatticeDecay
open DyadicPoisson NormalizedMinusEstimate TriplePhaseStationaryDyadic OffstationaryLattice

lemma product_decay {U : ℝ} (hU : 1≤U) (N : Fin 3 → ℝ) (hN : ∀i,1≤N i)
    (m : Fin 3 → ℤ) :
    (∏i : Fin 3,(1+N i/U*|(m i:ℝ)|)^(-(4:ℝ)))≤U^12*(weight m)^2 := by
  have hU0 : 0<U := by positivity
  have hp (i : Fin 3) : (1+N i/U*|(m i:ℝ)|)^(-(4:ℝ))≤
      U^4/(1+|(m i:ℝ)|)^4 := by
    have hNi := hN i
    have hab := abs_nonneg (m i:ℝ)
    have hbase : 0<1+N i/U*|(m i:ℝ)| := by positivity
    have hratio : (1+N i/U*|(m i:ℝ)|)⁻¹≤U/(1+|(m i:ℝ)|) := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hbase (by positivity)).mpr
      have he : U*(1+N i/U*|(m i:ℝ)|)=U+N i*|(m i:ℝ)| := by field_simp
      rw [he]
      nlinarith
    rw [Real.rpow_neg hbase.le,Real.rpow_ofNat,← inv_pow,← div_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 4
  calc
    _ ≤ ∏i : Fin 3,U^4/(1+|(m i:ℝ)|)^4 := Finset.prod_le_prod₀
      (fun i _ => Real.rpow_nonneg (by have := hN i;positivity) _) (fun i _ => hp i)
    _ = _ := by simp only [weight,Fin.prod_univ_three,div_eq_mul_inv,← inv_pow];ring

lemma derivative_scale {q L T c : ℝ} (hq : 1≤q) (hL : 0≤L)
    (hT : 1≤T) (hTq : T≤q) (hc : 1≤c) (hcq : c≤q^L)
    (n : DyadicSeries.Scale) (hscale : ∀i,scales n i≤q^L) :
    1≤c*(T+argumentScale n c) ∧ c*(T+argumentScale n c)≤2*q^(4*L+1) := by
  have hc0 : 0<c := by positivity
  have hq0 : 0<q := by positivity
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc0
  have hU : 1≤c*(T+argumentScale n c) := by nlinarith [mul_le_mul hc hT (by norm_num : (0:ℝ)≤1) (by positivity : 0≤c)]
  refine ⟨hU,?_⟩
  have hHq := ZeroPlusLargeRange.height_power hq n hscale
  calc
    _ = c*T+heightScale n := by unfold argumentScale heightScale;field_simp
    _ ≤ q^L*q+q^(3*L) := by gcongr
    _ = q^(L+1)+q^(3*L) := by rw [Real.rpow_add hq0,Real.rpow_one]
    _ ≤ q^(4*L+1)+q^(4*L+1) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
    _ = _ := by ring

/-- A summable squared lattice weight for the original transform, uniformly in polynomial physical scales. -/
theorem exists_squared_weight {L : ℝ} (hL : 0≤L) : ∃D : ℝ,0<D ∧
    ∀(q : ℕ) [NeZero q],∀χ : DirichletCharacter ℂ q,∀T d c : ℝ,
      1≤T → T≤q → 0<d → 1≤c → c≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → ∀m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖≤
        D*(q:ℝ)^(54*L+14)*(weight m)^2 := by
  obtain ⟨D,hD,hDb⟩ := RescaledPlusFourier.exists_normalized_plus_lattice_bound
    (δ := 1/4) (by norm_num) (by norm_num) 4 (by norm_num)
  refine ⟨4096*D,by positivity,?_⟩
  intro q _ χ T d c hT hTq hd hc hcq n hscale m
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by positivity
  have hc0 : 0<c := by positivity
  have hH := heightScale_pos n
  have hHq := ZeroPlusLargeRange.height_power hq1 n hscale
  have hX : 0<argumentScale n c := div_pos hH hc0
  have hXH : argumentScale n c≤heightScale n := div_le_self hH.le hc
  have he := PlusFrequencyPowers.envelope hq1 hL hH.le hHq hT hTq hX.le hXH
  have hU := derivative_scale hq1 hL hT hTq hc hcq n hscale
  have hN : ∀i,1≤scales n i := SupportedZeroModulus.scales_one_le n
  have hw := product_decay hU.1 (scales n) hN m
  have hb := hDb q χ T d c n hT hd hc0 m
  norm_num only at hb
  calc
    _ ≤ D*heightScale n*(argumentScale n c)^(1/2:ℝ)*T^(3/2:ℝ)*
        (c*(T+argumentScale n c))^12*(weight m)^2 := by
      apply hb.trans
      exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by dsimp [heightScale];ring)
    _ ≤ D*(q:ℝ)^(6*L+2)*(2*(q:ℝ)^(4*L+1))^12*(weight m)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hU.2 12) (by positivity) (by positivity)
      convert mul_le_mul_of_nonneg_left he hD.le using 1;ring
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hq0.le]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = 4096*D*((q:ℝ)^(6*L+2)*(q:ℝ)^((4*L+1)*12))*(weight m)^2 := by ring
        _ = _ := by rw [← Real.rpow_add hq0];congr 3;ring

/-- Combining a frequency-uniform saving with squared Fourier decay retains an
absolutely summable lattice majorant; no zero mode is omitted. -/
lemma interpolate {q a B D E x w : ℝ} (hq : 0<q) (hD : 0≤D) (hE : 0≤E)
    (hx : 0≤x) (hw : 0≤w) (hsmall : x≤D*q^(-(2*B+a)))
    (hweight : x≤E*q^a*w^2) : x≤(D+E+1)*q^(-B)*w := by
  have hsq : x^2≤D*E*(q^(-B)*w)^2 := by
    have hmul := mul_le_mul hsmall hweight hx (by positivity)
    rw [← sq] at hmul
    apply hmul.trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hq.le]
    norm_num only [Nat.cast_ofNat]
    calc
      _ = D*E*(q^(-(2*B+a))*q^a)*w^2 := by ring
      _ = _ := by
        rw [← Real.rpow_add hq]
        have he : q^(-(2*B+a)+a)=q^(-B*2) := by congr 1;ring
        rw [he]
        ring
  have hc : D*E≤(D+E+1)^2 := by nlinarith [sq_nonneg D,sq_nonneg E]
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (q^(-B)*w))
  have htarget : 0≤(D+E+1)*q^(-B)*w := by positivity
  nlinarith [sq_nonneg (x-(D+E+1)*q^(-B)*w)]

end DirichletWeylBound.ZeroLatticeDecay
