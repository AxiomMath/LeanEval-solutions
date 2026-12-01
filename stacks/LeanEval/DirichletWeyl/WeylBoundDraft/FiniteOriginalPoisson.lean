module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePoissonSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroNumerology
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteOriginalPoisson
open Complex Real
open ZeroDyadicAssembly (Index primal modulus moduli)

/-- Actual spatial sum/c, extended by zero at the excluded modulus zero. -/
def originalTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (d : ℕ) (n : DyadicSeries.Scale) (r : ℕ) (b : Bool) : ℂ :=
  if hr : r=0 then 0 else
    let : NeZero r := ⟨hr⟩
    FrequencyPoissonConsumer.original (r := r) χ T d n b

def approximationTerm (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (d : ℕ) (n : DyadicSeries.Scale) (r : ℕ) (b : Bool) : ℂ :=
  if hr : r=0 then 0 else
    let : NeZero r := ⟨hr⟩
    (∑'m,FiniteFrequencyWindow.zero (ActualFrequencyTruncation.term (r := r) χ T d n b) m)+
      FiniteFrequencyWindow.dyadic N (ActualFrequencyTruncation.term (r := r) χ T d n b)

/-- Actual finite outer original sum: no infinite AFE/modulus truncation is asserted. -/
def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (D : ℕ) (S : ℕ → Finset Index) : ℂ :=
  FinitePoissonSum.total q D S (originalTerm χ T)

def approximation (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (D : ℕ) (S : ℕ → Finset Index) : ℂ :=
  FinitePoissonSum.total q D S (approximationTerm N χ T)

lemma card_moduli_le {q : ℕ} [NeZero q] (C : ℝ) (hC : 0≤C) :
    ((moduli q C).card:ℝ)≤2*C := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by positivity
  have hb (r : ℕ) (hr : r∈moduli q C) := (ZeroDyadicAssembly.mem_moduli (NeZero.pos q) hC).mp hr
  exact (SupportedZeroNumerology.card_moduli_le _ hq0 hC
    (fun r hr => ⟨(hb r hr).1,(hb r hr).2.2⟩)).trans
      ((div_le_iff₀ hq0).mpr (by nlinarith))

/-- One q-dependent dyadic frequency cutoff approximates all polynomial finite original
outer sums, with arbitrary q-saving and every genuine coefficient retained. -/
theorem exists_approximation {L B : ℝ} (hL : 0≤L) (hB : 0<B) :
    ∃M : ℕ,∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],2≤q →
      ∃N : ℕ,(2:ℝ)^N≤(q:ℝ)^((M+2:ℕ):ℝ) ∧
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ∀D : ℕ,(D:ℝ)≤(q:ℝ)^L → ∀S : ℕ → Finset Index,
      (∀d∈Finset.Icc 1 D,∀v∈S d,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      ‖original χ T D S-approximation N χ T D S‖≤K*(q:ℝ)^(-B) := by
  let B' := B+2*L+2
  obtain ⟨M,K,hK,happrox⟩ := DyadicFrequencyPoisson.exists_approximation
    (L := L+1) (B := B') (by linarith) (by dsimp [B'];linarith)
  obtain ⟨V,hV,hcard⟩ := DyadicScaleCount.exists_card_bound 4 hL (by norm_num : (0:ℝ)<1)
  refine ⟨M,8*K*V,by positivity,?_⟩
  intro q _ hq
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by linarith
  have hq0 : (0:ℝ)<q := by positivity
  obtain ⟨N,hN,hNerr⟩ := happrox q hq
  refine ⟨N,hN,?_⟩
  intro χ hχ T hT hTq D hD S hS
  have hs (d : ℕ) (hd : d∈Finset.Icc 1 D) : ((S d).card:ℝ)≤V*(q:ℝ) := by
    simpa only [Real.rpow_one] using hcard q hq1 (S d) (hS d hd)
  have hm (d : ℕ) (hd : d∈Finset.Icc 1 D) (v : Index) (hv : v∈S d) :
      ((moduli q (modulus v)).card:ℝ)≤2*(q:ℝ)^L :=
    (card_moduli_le (modulus v) (by unfold modulus;positivity)).trans
      (mul_le_mul_of_nonneg_left (hS d hd v hv 3) (by norm_num))
  have herr (d : ℕ) (hd : d∈Finset.Icc 1 D) (_hc : d.Coprime q)
      (v : Index) (hv : v∈S d) (r : ℕ) (hr : r∈moduli q (modulus v)) (b : Bool) :
      ‖originalTerm χ T d (primal v) r b-approximationTerm N χ T d (primal v) r b‖≤K*(q:ℝ)^(-B') := by
    have hb := (ZeroDyadicAssembly.mem_moduli (NeZero.pos q)
      (show 0≤modulus v by unfold modulus;positivity)).mp hr
    have hr0 : r≠0 := hb.1.ne'
    let : NeZero r := ⟨hr0⟩
    have hd0 : (0:ℝ)<d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hcq : ((q*r:ℕ):ℝ)≤(q:ℝ)^(L+1) := by
      rw [Real.rpow_add hq0,Real.rpow_one]
      calc
        _ ≤ 2*modulus v := by simpa only [Nat.cast_mul] using hb.2.2
        _ ≤ 2*(q:ℝ)^L := mul_le_mul_of_nonneg_left (hS d hd v hv 3) (by norm_num)
        _ ≤ _ := by nlinarith [Real.rpow_nonneg hq0.le L]
    have hprimal : ∀i,DyadicPoisson.scales (primal v) i≤(q:ℝ)^(L+1) := by
      intro i
      have hpow := Real.rpow_le_rpow_of_exponent_le hq1 (show L≤L+1 by linarith)
      fin_cases i <;> exact (hS d hd v hv _).trans hpow
    simpa only [originalTerm,approximationTerm,dite_eq_right hr0] using
      hNerr r χ hχ T d hT hTq hd0 hcq (primal v) hprimal b
  have he := FinitePoissonSum.norm_total_error_le q D S (originalTerm χ T)
    (approximationTerm N χ T) (by positivity : 0≤K*(q:ℝ)^(-B'))
    (by positivity : 0≤V*(q:ℝ)) (by positivity : 0≤2*(q:ℝ)^L) hs hm herr
  apply he.trans
  calc
    _ ≤ 4*(K*(q:ℝ)^(-B'))*(q:ℝ)^L*(V*q)*(2*(q:ℝ)^L) := by gcongr
    _ = 8*K*V*((q:ℝ)^(-B')*(q:ℝ)^L*(q:ℝ)^(1:ℝ)*(q:ℝ)^L) := by rw [Real.rpow_one];ring
    _ = 8*K*V*(q:ℝ)^(-B'+L+1+L) := by rw [← Real.rpow_add hq0,← Real.rpow_add hq0,← Real.rpow_add hq0]
    _ ≤ _ := by gcongr;dsimp [B'];linarith

end DirichletWeylBound.FiniteOriginalPoisson
