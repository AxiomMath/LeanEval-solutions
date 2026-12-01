module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroPlusMassLargeRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroMinusAllRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalRangeThreshold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroAllRangeAssembly
open DyadicPoisson NormalizedMinusEstimate ZeroDyadicAssembly

/-- Genuine physical zero-mode hypotheses, with no Bessel-argument restriction. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  q/2≤modulus v ∧ scales (primal v) 1*scales (primal v) 2≤q^2*T^2*(q^η)^2

/-- Full actual modulus-band zero mass, both signs and every coordinate pattern.
All constants and the optional conductor threshold precede the physical parameters. -/
theorem exists_band_bound {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d C : ℝ,
      1≤T → T≤q → 0<d → (q:ℝ)/2≤C → C≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) →
      scales n 1*scales n 2≤(q:ℝ)^2*T^2*((q:ℝ)^η)^2 → ∀s : Finset ℕ,
      (∀r∈s,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C) →
      (∑r∈s,(ActualZeroModulus.mass χ T d n false r+ActualZeroModulus.mass χ T d n true r))≤
        K*T^13*(q:ℝ)^ε := by
  obtain ⟨ηl,Kl,hηl,hηl1,hKl,hl⟩ := ActualZeroModulusLoss.exists_bound (L+1) (by linarith) hε
  obtain ⟨Kh,hKh,hh⟩ := ZeroMinusAllRange.exists_large_mass_bound (ε := ε/8) (by positivity)
  obtain ⟨Kd,hKd,hdv⟩ := ZeroModulusLoss.exists_bound hε
  let η : ℝ := min ηl (min 1 (ε/16))
  have hη : 0<η := lt_min hηl (lt_min zero_lt_one (by positivity))
  obtain ⟨κ,Q₀,hκ,hκη,hQ₀,hthreshold⟩ := PhysicalRangeThreshold.exists_parameters hη
  obtain ⟨Kp,hKp,hp⟩ := ZeroPlusMassLargeRange.exists_mass_bound (L := L+1) (B := L+1) (by linarith) hκ
  refine ⟨η,Q₀,2*Kl+2*Kp+Kh*Kd,hη,(min_le_right _ _).trans (min_le_left _ _),hQ₀,by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T d C hT hTq hd hC hCq n hscale hpair s hs
  have hq0 : 0<q := by omega
  have hqR : (0:ℝ)<q := by exact_mod_cast hq0
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq2R : (2:ℝ)≤q := by exact_mod_cast hq2
  have hC0 : 0<C := lt_of_lt_of_le (by positivity) hC
  have hT13 : 1≤T^13 := one_le_pow₀ hT
  have hqε : 1≤(q:ℝ)^ε := Real.one_le_rpow hq1 hε.le
  have hTP : 1≤T^13*(q:ℝ)^ε := one_le_mul_of_one_le_of_one_le hT13 hqε
  have hcap (r : ℕ) (hr : r∈s) : ((q*r:ℕ):ℝ)≤(q:ℝ)^(L+1) := by
    calc
      _ ≤ 2*C := by simpa only [Nat.cast_mul] using (hs r hr).2.2
      _ ≤ (q:ℝ)*(q:ℝ)^L := mul_le_mul hq2R hCq (by positivity) hqR.le
      _ = _ := by rw [Real.rpow_add hqR,Real.rpow_one];ring
  have hηl' : (q:ℝ)^η≤(q:ℝ)^ηl := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
  rw [Finset.sum_add_distrib]
  by_cases hX : argumentScale n C≤T^2*(q:ℝ)^η
  · have hpair' : scales n 1*scales n 2≤(q:ℝ)^2*T^2*((q:ℝ)^ηl)^2 := hpair.trans (by gcongr)
    have hX' : argumentScale n C≤T^2*(q:ℝ)^ηl := hX.trans (by gcongr)
    have hp0 := hl q hq2 hq χ hχ T d C hT hTq hd hC n hpair' hX' s false hs hcap
    have hm0 := hl q hq2 hq χ hχ T d C hT hTq hd hC n hpair' hX' s true hs hcap
    have hnon : 0≤(2*Kp+Kh*Kd)*T^13*(q:ℝ)^ε := by positivity
    nlinarith only [hp0,hm0,hnon]
  · have hpow := hthreshold (q:ℝ) hqQ
    have hlocal (r : ℕ) (hr : r∈s) : T^2*(q:ℝ)^κ≤argumentScale n ((q*r:ℕ):ℝ) := by
      have hc : (0:ℝ)<((q*r:ℕ):ℝ) := by have := (hs r hr).1;positivity
      have hb := ZeroMinusAllRange.argument_band_lower n hc hC0
        (by simpa only [Nat.cast_mul] using (hs r hr).2.2)
      have h2 := PhysicalRangeThreshold.factor_two hqR (sq_nonneg T) hpow
      have he : (q:ℝ)^(2*κ)≤(q:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left he (sq_nonneg T)
      linarith only [h2,hmul,hb,hX]
    have hlarge (r : ℕ) (hr : r∈s) : 1≤argumentScale n ((q*r:ℕ):ℝ) := by
      have ht := one_le_pow₀ hT (n := 2)
      have hqκ := Real.one_le_rpow hq1 hκ.le
      have hm := mul_le_mul ht hqκ (by norm_num : (0:ℝ)≤1) (sq_nonneg T)
      exact (by simpa using hm : 1≤T^2*(q:ℝ)^κ).trans (hlocal r hr)
    have hp0 : (∑r∈s,ActualZeroModulus.mass χ T d n false r)≤2*Kp := by
      have hscale' (i : Fin 3) : scales n i≤(q:ℝ)^(L+1) :=
        (hscale i).trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      have hb (r : ℕ) (hr : r∈s) : ActualZeroModulus.mass χ T d n false r≤Kp*(q:ℝ)^(-(L+1)) := by
        let : NeZero r := ⟨(hs r hr).1.ne'⟩
        exact hp q r χ hχ T d hT hTq hd (hcap r hr) n hscale' (hlocal r hr)
      have hcard := SupportedZeroNumerology.card_moduli_le s hqR hC0.le
        (fun r hr => ⟨(hs r hr).1,(hs r hr).2.2⟩)
      have hcard' : (s.card:ℝ)≤2*(q:ℝ)^L := hcard.trans
        ((div_le_self (by positivity : 0≤2*C) hq1).trans (by gcongr))
      calc
        _ ≤ ∑_r∈s,Kp*(q:ℝ)^(-(L+1)) := Finset.sum_le_sum hb
        _ = (s.card:ℝ)*(Kp*(q:ℝ)^(-(L+1))) := by simp
        _ ≤ (2*(q:ℝ)^L)*(Kp*(q:ℝ)^(-(L+1))) := mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 2*Kp*(q:ℝ)^(-1:ℝ) := by
          calc
            _ = 2*Kp*((q:ℝ)^L*(q:ℝ)^(-(L+1))) := by ring
            _ = _ := by rw [← Real.rpow_add hqR];congr 2;ring
        _ ≤ _ := by
          have he : (q:ℝ)^(-1:ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0≤2*Kp)
    have hD : 1≤(q:ℝ)^(ε/16) := Real.one_le_rpow hq1 (by positivity)
    have hηD : (q:ℝ)^η≤(q:ℝ)^(ε/16) := Real.rpow_le_rpow_of_exponent_le hq1
      ((min_le_right _ _).trans (min_le_right _ _))
    have hm0 := hh q hq0 hq χ hχ T d C ((q:ℝ)^(ε/16)) hT hd hD hC n
      (hpair.trans (by gcongr)) s hs hlarge
    have hm1 : (∑r∈s,ActualZeroModulus.mass χ T d n true r)≤Kh*Kd*T^13*(q:ℝ)^ε := by
      calc
        _ ≤ Kh*T^13*((q:ℝ)^(ε/16))^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8) := hm0
        _ ≤ Kh*T^13*((q:ℝ)^(ε/16))^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8+ε/8) := by
          gcongr
          linarith
        _ = Kh*T^13*(((q:ℝ)^(ε/16))^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8+ε/8)) := by ring
        _ ≤ Kh*T^13*(Kd*(q:ℝ)^ε) := mul_le_mul_of_nonneg_left (hdv q hq0) (by positivity)
        _ = _ := by ring
    have hp1 : 2*Kp≤2*Kp*T^13*(q:ℝ)^ε := by
      have h := mul_le_mul_of_nonneg_left hTP (by positivity : 0≤2*Kp)
      nlinarith only [h]
    have hn : 0≤2*Kl*T^13*(q:ℝ)^ε := by positivity
    nlinarith only [hp0,hm1,hp1,hn]

/-- Both signs and every actual four-dimensional dyadic index, with fixed height
exponent thirteen and no X restriction or finite-field cancellation assumption. -/
theorem exists_sum_bound {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,
      1≤T → T≤q → 0<d → ∀S : Finset Index,
      (∀v∈S,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) → (∀v∈S,admissible q T η v) →
      (∑v∈S,ZeroDyadicAssembly.mass χ T d v)≤K*T^13*(q:ℝ)^ε := by
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hb⟩ := exists_band_bound hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 4 hL (half_pos hε)
  refine ⟨η,Q₀,K*D,hη,hη1,hQ₀,mul_pos hK hD,?_⟩
  intro q _ hq2 hq hqQ χ hχ T d hT hTq hd S hscale hadm
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hp (v : Index) (hv : v∈S) : ZeroDyadicAssembly.mass χ T d v≤K*T^13*(q:ℝ)^(ε/2) := by
    have hC : 0<modulus v := by unfold modulus;positivity
    have hsc (i : Fin 3) : scales (primal v) i≤(q:ℝ)^L := by
      fin_cases i <;> exact hscale v hv _
    exact hb q hq2 hq hqQ χ hχ T d (modulus v) hT hTq hd (hadm v hv).1
      (hscale v hv 3) (primal v) hsc (hadm v hv).2 (moduli q (modulus v))
      (fun r hr => (mem_moduli (NeZero.pos q) hC.le).mp hr)
  calc
    _ ≤ ∑_v∈S,K*T^13*(q:ℝ)^(ε/2) := Finset.sum_le_sum hp
    _ = (S.card:ℝ)*(K*T^13*(q:ℝ)^(ε/2)) := by simp
    _ ≤ (D*(q:ℝ)^(ε/2))*(K*T^13*(q:ℝ)^(ε/2)) :=
      mul_le_mul_of_nonneg_right (hcount (q:ℝ) hq1 S hscale) (by positivity)
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)=(q:ℝ)^ε := by rw [← Real.rpow_add hq0];congr 1;ring
      calc
        _ = K*D*T^13*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.ZeroAllRangeAssembly
