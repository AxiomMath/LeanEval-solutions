module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroOutsideCount
open AdmissibleShortDyadicWindow AdmissibleShortHFullFamily AdmissibleShortFiniteRestriction
open DyadicPoisson NormalizedMinusEstimate

lemma sqrt_volume_le {Q : ℝ} (hQ : 2≤Q) {v : DyadicTailSummation.Index} (hv : v∈good Q) :
    Real.sqrt (volumeScale v.2)≤Q^9 := by
  obtain ⟨hd,h0,h1,h2⟩ := inside_bounds hQ ((mem_good hQ v).mp hv)
  have hN : 1≤volumeScale v.2 := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    · exact one_le_pow₀ (by norm_num)
  have hvol : volumeScale v.2≤Q^9 := by
    change (2:ℝ)^v.2.1.1*2^v.2.1.2*2^v.2.2≤_
    calc
      _ ≤ Q^3*Q^3*Q^3 := by gcongr
      _ = _ := by ring
  have hs : Real.sqrt (volumeScale v.2)≤volumeScale v.2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  exact hs.trans hvol

lemma initial_card (N : ℕ) : ((PositiveFourReindex.initial N).card:ℝ)≤N := by
  exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range N))

lemma frequency_card (N : ℕ) : ((FrequencyLatticeTail.box (N:ℝ)).card:ℝ)=(2*(N:ℝ)+1)^3 := by
  have hn : (Finset.Icc (-(N:ℤ)) (N:ℤ)).card=2*N+1 := by rw [Int.card_Icc];omega
  have h : (FrequencyLatticeTail.box (N:ℝ)).card=(2*N+1)^3 := by
    simp only [FrequencyLatticeTail.box,Int.floor_natCast,Fintype.card_piFinset,hn,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  exact_mod_cast h

/-- Explicit modulus and frequency cutoffs cost a fixed polynomial, with no frequency omitted. -/
lemma cutoff_mass (q : ℕ) [NeZero q] {T : ℝ} (hT : 1≤T) (M : ℕ) :
    ((PositiveFourReindex.initial (modulusCutoff q T M)).card:ℝ)*
      ((FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ)).card:ℝ)≤
      27*((q:ℝ)*T)^(ShortModulusScalar.cutoffExponent M+3*frequencyExponent M) := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq hT
  have hq0 : (0:ℝ)<q := by linarith
  have hmod : (modulusCutoff q T M:ℝ)≤((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M := by
    apply (Nat.floor_le (by positivity : 0≤((q:ℝ)*T)^modulusOrder M/(q:ℝ))).trans
    rw [modulusOrder,Real.rpow_natCast]
    exact div_le_self (by positivity) hq
  have hfreq : (frequencyCutoff q T M:ℝ)≤((q:ℝ)*T)^frequencyExponent M := by
    exact (Nat.floor_le (by positivity)).trans_eq (Real.rpow_natCast _ _)
  have hfreq1 : 1≤((q:ℝ)*T)^frequencyExponent M := one_le_pow₀ hQ
  calc
    _ ≤ ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M*
        (3*((q:ℝ)*T)^frequencyExponent M)^3 := by
      rw [frequency_card]
      apply mul_le_mul ((initial_card _).trans hmod) _ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by rw [pow_add,pow_mul];ring

end DirichletWeylBound.AdmissibleShortZeroOutsideCount
