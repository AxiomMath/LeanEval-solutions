module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoffBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModulusBoundaryScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.BroadFrequencyMask
open ProductMellin

def point (r : ℝ) (m : Fin 3→ℤ) : Space 4 :=
  WithLp.toLp 2 ![|(m 0:ℝ)|,|(m 1:ℝ)|,|(m 2:ℝ)|,r]

lemma point_frequency (r : ℝ) (m : Fin 3→ℤ) (i : Fin 3) : point r m i.castSucc=|(m i:ℝ)| := by
  fin_cases i <;> rfl

/-- Actual frequency component of the broad-minus-original four-cutoff difference. -/
def mask (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) (m : Fin 3→ℤ) : ℝ :=
  BroadIntegerCutoff.scalar (AdmissibleShortHFullFamily.modulusCutoff q T M) r*
    (BroadFourCutoffBoundary.frequencyBroad (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)-
      BroadFourCutoffBoundary.frequencyOriginal (AdmissibleShortHFullFamily.cutoffs q T M) (point r m))

lemma nonneg (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) (m : Fin 3→ℤ) : 0≤mask q T M r m :=
  mul_nonneg (BroadIntegerCutoff.nonneg _ _) (BroadFourCutoffBoundary.frequency_error_bounds _ _).1

lemma le_one (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) (m : Fin 3→ℤ) : mask q T M r m≤1 := by
  exact (mul_le_mul (BroadIntegerCutoff.le_one _ _)
    (BroadFourCutoffBoundary.frequency_error_bounds _ _).2
    (BroadFourCutoffBoundary.frequency_error_bounds _ _).1 zero_le_one).trans_eq (by ring)

lemma norm_le_one (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) (m : Fin 3→ℤ) : ‖(mask q T M r m:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg q T M r m)]
  exact le_one q T M r m

lemma abs_le_floor {R : ℝ} {m : ℤ} (hm : |(m:ℝ)|≤R) : |(m:ℝ)|≤(⌊R⌋₊:ℝ) := by
  have hn : (m.natAbs:ℝ)≤R := by simpa only [Nat.cast_natAbs,Int.cast_abs] using hm
  have hf : m.natAbs≤⌊R⌋₊ := Nat.le_floor hn
  have hfR : (m.natAbs:ℝ)≤(⌊R⌋₊:ℝ) := by exact_mod_cast hf
  simpa only [Nat.cast_natAbs,Int.cast_abs] using hfR

lemma zero_in_box (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) {m : Fin 3→ℤ}
    (hm : m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))) :
    mask q T M r m=0 := by
  have hz : BroadFourCutoffBoundary.frequencyBroad (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)-
      BroadFourCutoffBoundary.frequencyOriginal (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)=0 := by
    apply BroadFourCutoffBoundary.frequency_error_zero
    intro i
    rw [point_frequency]
    have hi := abs_le_floor ((FrequencyLatticeTail.mem_box.mp hm) i)
    fin_cases i <;> exact hi
  unfold mask
  rw [hz,mul_zero]
lemma zero_of_zero (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) {m : Fin 3→ℤ} {i : Fin 3}
    (hi : m i=0) : mask q T M r m=0 := by
  have hb : BroadFourCutoffBoundary.frequencyBroad (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [point_frequency,hi,Int.cast_zero,abs_zero]
    unfold BroadIntegerCutoff.scalar
    rw [mul_zero,zero_sub,Real.smoothTransition.zero_of_nonpos (by norm_num),zero_mul]
  have ho : BroadFourCutoffBoundary.frequencyOriginal (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)=0 := by
    have hl := BroadFourCutoffBoundary.frequency_le (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)
    rw [hb] at hl
    exact le_antisymm hl (BroadFourCutoffBoundary.frequency_nonneg _ _)
  simp only [mask,hb,ho,sub_self,mul_zero]

lemma frequency_support (q : ℕ) (T : ℝ) (M : ℕ) (r : ℝ) {m : Fin 3→ℤ}
    (hm : mask q T M r m≠0) :
    m∈FrequencyLatticeTail.box (2*((AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)+1)) := by
  have hb : BroadFourCutoffBoundary.frequencyBroad (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)≠0 := by
    intro he
    have hl := BroadFourCutoffBoundary.frequency_le (AdmissibleShortHFullFamily.cutoffs q T M) (point r m)
    rw [he] at hl
    have ho := le_antisymm hl (BroadFourCutoffBoundary.frequency_nonneg _ _)
    exact hm (by simp only [mask,he,ho,sub_self,mul_zero])
  apply FrequencyLatticeTail.mem_box.mpr
  intro i
  have hi := (BroadIntegerCutoff.support _ ((Finset.prod_ne_zero_iff.mp hb) i (Finset.mem_univ i))).2
  rw [point_frequency] at hi
  fin_cases i <;> exact hi

lemma modulus_real_support (q : ℕ) (T : ℝ) (M : ℕ) {r : ℝ} {m : Fin 3→ℤ}
    (hm : mask q T M r m≠0) : r≤2*((AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)+1) := by
  apply (BroadIntegerCutoff.support _ ?_).2
  intro he
  exact hm (by simp only [mask,he,zero_mul])

lemma modulus_support {q : ℕ} [NeZero q] {T : ℝ} {M r : ℕ} {m : Fin 3→ℤ}
    (hT : 1≤T) (hQ : 2≤(q:ℝ)*T) (hm : mask q T M ((r+1:ℕ):ℝ) m≠0) :
    r∈DyadicTailModuli.moduli q ((q:ℝ)*T) (AdmissibleShortFiniteRestriction.modulusOrder M+2) := by
  have hs : BroadIntegerCutoff.scalar (AdmissibleShortHFullFamily.modulusCutoff q T M) ((r+1:ℕ):ℝ)≠0 := by
    intro he
    exact hm (by simp only [mask,he,zero_mul])
  have hnat : r+1≤2*(AdmissibleShortHFullFamily.modulusCutoff q T M+1) := by
    exact_mod_cast (BroadIntegerCutoff.support _ hs).2
  have hL : 1≤AdmissibleShortFiniteRestriction.modulusOrder M := by
    unfold AdmissibleShortFiniteRestriction.modulusOrder ShortModulusScalar.cutoffExponent
    push_cast
    have hM : (0:ℝ)≤M := Nat.cast_nonneg M
    linarith
  have hqL : (q:ℝ)≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by
    calc
      (q:ℝ)≤(q:ℝ)*T := le_mul_of_one_le_right (Nat.cast_nonneg q) hT
      _ = ((q:ℝ)*T)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  apply (DyadicTailModuli.mem_moduli (NeZero.one_le : 1≤q) (by linarith)).mpr
  simpa only [Nat.cast_mul] using ModulusBoundaryScale.upper (q:=(q:ℝ))
    (Q:=(q:ℝ)*T) (L:=AdmissibleShortFiniteRestriction.modulusOrder M)
    (by exact_mod_cast (NeZero.pos q)) hQ hqL hnat
end DirichletWeylBound.BroadFrequencyMask
