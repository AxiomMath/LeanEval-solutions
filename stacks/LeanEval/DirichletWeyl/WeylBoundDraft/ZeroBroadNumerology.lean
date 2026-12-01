module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroDyadicCover
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroBroadNumerology
open Real AdmissibleShortZeroNumerology

lemma coefficient_nonneg (q r : ℕ) (N : Fin 3 → ℝ) (R Δ : ℝ)
    (hq : 0<q) (hr : 0<r) (hN : ∀i,1≤N i) (hR : 0<R) (hΔ : 0≤Δ) :
    0≤coefficient q r N R Δ := by
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  unfold coefficient SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
  split_ifs <;> positivity

/-- The literal resonance interval lies in eight fixed modulus shells. -/
lemma physical_cover (s : Finset ℕ) (q : ℕ) (hq : 0<q) (N : Fin 3 → ℝ)
    (hN : ∀i,1≤N i) {T : ℝ} (hT : 0<T)
    (hs : ∀r∈s,0<r ∧ T/(16*Real.pi)≤sqrt (N 0*N 1*N 2)/((q:ℝ)*r) ∧
      sqrt (N 0*N 1*N 2)/((q:ℝ)*r)≤4*T) :
    ∀r∈s,∃j∈Finset.range 8,
      (sqrt (N 0*N 1*N 2)/(4*T))*(2:ℝ)^j≤(q:ℝ)*r ∧
      (q:ℝ)*r≤2*((sqrt (N 0*N 1*N 2)/(4*T))*(2:ℝ)^j) := by
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have hV : 0<sqrt (N 0*N 1*N 2) := sqrt_pos.mpr (by positivity)
  apply ZeroDyadicCover.modulus_cover q (by positivity) s
  intro r hr
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hr0 : (0:ℝ)<r := by exact_mod_cast (hs r hr).1
  have hqr : 0<(q:ℝ)*r := mul_pos hq0 hr0
  refine ⟨?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0<4*T)).mpr (by
      simpa [mul_comm] using (div_le_iff₀ hqr).mp (hs r hr).2.2)
  · have h := (div_le_div_iff₀ (by positivity : 0<16*Real.pi) hqr).mp (hs r hr).2.1
    have hpi : Real.pi≤4 := Real.pi_lt_four.le
    have hb : (q:ℝ)*r≤16*Real.pi*sqrt (N 0*N 1*N 2)/T := (le_div_iff₀ hT).mpr (by nlinarith)
    calc
      _ ≤ 16*Real.pi*sqrt (N 0*N 1*N 2)/T := hb
      _ ≤ 64*sqrt (N 0*N 1*N 2)/T := by gcongr;linarith
      _ = _ := by ring

/-- Sharp arithmetic bound on the entire actual constant resonance band, with the first-zero
r=1 plane retained. Physical T is not changed in any Fourier transform by this arithmetic lemma. -/
theorem sum_le (s : Finset ℕ) (q : ℕ) (hq : 0<q) (N : Fin 3 → ℝ)
    (hN : ∀i,1≤N i) (R : ℕ → ℝ) {T D Δ : ℝ} (hT : 32≤T) (hD : 1≤D) (hΔ : 0≤Δ)
    (hpair : N 1*N 2≤(q:ℝ)^2*T^2*D^2)
    (hs : ∀r∈s,0<r ∧ T/(16*Real.pi)≤sqrt (N 0*N 1*N 2)/((q:ℝ)*r) ∧
      sqrt (N 0*N 1*N 2)/((q:ℝ)*r)≤4*T)
    (hR : ∀r∈s,0<R r ∧ R r≤D) :
    (∑r∈s,coefficient q r N (R r) Δ)≤(66*128^4)*Δ*T*D^4*(q.divisors.card:ℝ)^2 := by
  classical
  have hT0 : 0<T := by linarith
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have hV : 0<sqrt (N 0*N 1*N 2) := sqrt_pos.mpr (by positivity)
  let C0 := sqrt (N 0*N 1*N 2)/(4*T)
  have hC0 : 0<C0 := by dsimp [C0];positivity
  let P : ℕ → ℕ → Prop := fun j r=>C0*(2:ℝ)^j≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*(C0*(2:ℝ)^j)
  have hcover : ∀r∈s,∃j∈Finset.range 8,P j r := physical_cover s q hq N hN hT0 hs
  have hnonneg (r : ℕ) (hr : r∈s) : 0≤coefficient q r N (R r) Δ :=
    coefficient_nonneg q r N (R r) Δ hq (hs r hr).1 hN (hR r hr).1 hΔ
  have hbound (j : ℕ) (hj : j∈Finset.range 8) :
      (∑r∈s.filter (P j),coefficient q r N (R r) Δ)≤
        264*Δ*(T/32)*(128*D)^4*(q.divisors.card:ℝ)^2 := by
    by_cases hne : (s.filter (P j)).Nonempty
    · obtain ⟨r,hr⟩ := hne
      have hmem := Finset.mem_filter.mp hr
      have hq0 : (0:ℝ)<q := by exact_mod_cast hq
      have hr1 : (1:ℝ)≤r := by exact_mod_cast (hs r hmem.1).1
      have hC : (q:ℝ)/2≤C0*(2:ℝ)^j := by
        have hqr : (q:ℝ)≤(q:ℝ)*r := by nlinarith
        have h := hmem.2.2
        linarith
      have hpow : 1≤(2:ℝ)^j ∧ (2:ℝ)^j≤128 := by
        have hj' := Finset.mem_range.mp hj
        interval_cases j <;> norm_num
      have hpow0 : 0<(2:ℝ)^j := by positivity
      have hX : sqrt (N 0*N 1*N 2)/(C0*(2:ℝ)^j)=4*T/(2:ℝ)^j := by
        dsimp [C0]
        field_simp
      apply AdmissibleShortZeroNumerology.sum_le (s.filter (P j)) q hq N hN R hC
        (by linarith) (by linarith) hΔ ?_ ?_ ?_ ?_ ?_
      · nlinarith [sq_nonneg ((q:ℝ)*T*D)]
      · rw [hX]
        apply (le_div_iff₀ hpow0).mpr
        nlinarith [mul_le_mul_of_nonneg_left hpow.2 hT0.le]
      · rw [hX]
        apply (div_le_iff₀ hpow0).mpr
        have hpD : 1≤D*(2:ℝ)^j := by
          nlinarith [mul_nonneg (by linarith : 0≤D-1) (by linarith [hpow.1] : 0≤(2:ℝ)^j-1)]
        nlinarith
      · intro a ha
        have hm := Finset.mem_filter.mp ha
        refine ⟨(hs a hm.1).1,?_,hm.2.2⟩
        have hp : 0≤C0*(2:ℝ)^j := by positivity
        exact (by linarith : C0*(2:ℝ)^j/2≤C0*(2:ℝ)^j).trans hm.2.1
      · intro a ha
        have hm := Finset.mem_filter.mp ha
        exact ⟨(hR a hm.1).1,(hR a hm.1).2.trans (by nlinarith)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      positivity
  calc
    _ ≤ ∑j∈Finset.range 8,∑r∈s.filter (P j),coefficient q r N (R r) Δ :=
      ZeroDyadicCover.sum_le_sum_cover s (Finset.range 8) P _ hnonneg hcover
    _ ≤ ∑_j∈Finset.range 8,264*Δ*(T/32)*(128*D)^4*(q.divisors.card:ℝ)^2 :=
      Finset.sum_le_sum (fun j hj=>hbound j hj)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

end DirichletWeylBound.ZeroBroadNumerology
