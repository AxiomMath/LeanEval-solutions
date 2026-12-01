module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicMinusBound
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimalBlockSupport
open Complex MeasureTheory CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson CompleteCharacterSum

/-- A finite integer box containing the complete actual dyadic primal support. -/
def box (n : DyadicSeries.Scale) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc 1 ((2*2^(DyadicPoisson.indices n i) : ℕ) : ℤ))

lemma mem_box {n : DyadicSeries.Scale} {m : Fin 3 → ℤ} : m∈box n ↔
    ∀ i, 1≤(m i : ℝ) ∧ (m i : ℝ)≤2*DyadicPoisson.scales n i := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · exact_mod_cast hl
    · simpa only [DyadicPoisson.scales,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (show (m i:ℝ)≤((2*2^(DyadicPoisson.indices n i):ℕ):ℝ) by exact_mod_cast hu)
  · rintro ⟨hl,hu⟩
    constructor
    · exact_mod_cast hl
    · have hu' : (m i:ℝ)≤((2*2^(DyadicPoisson.indices n i):ℕ):ℝ) := by
        simpa only [DyadicPoisson.scales,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hu
      exact_mod_cast hu'

lemma card_box (n : DyadicSeries.Scale) : ((box n).card : ℝ)=
    8*(DyadicPoisson.scales n 0*DyadicPoisson.scales n 1*DyadicPoisson.scales n 2) := by
  have hi (i : Fin 3) : (Finset.Icc (1:ℤ) ((2*2^(DyadicPoisson.indices n i):ℕ):ℤ)).card =
      2*2^(DyadicPoisson.indices n i) := by
    rw [Int.card_Icc]
    simp only [add_sub_cancel_right,Int.toNat_natCast]
  simp only [box,Fintype.card_piFinset]
  simp_rw [hi]
  simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Fin.prod_univ_succ,DyadicPoisson.scales]
  norm_num
  ring

lemma mem_box_of_value_ne_zero (n : DyadicSeries.Scale) {m : Fin 3 → ℤ}
    (hm : DyadicPoisson.value n (latticePoint 3 1 m)≠0) : m∈box n := by
  apply mem_box.mpr
  intro i
  have h := DyadicPoisson.value_support n hm i
  simp only [latticePoint_apply,one_mul] at h
  have hp := DyadicPoisson.scales_pos n i
  have hpos : (0:ℝ)<m i := (div_pos hp (by norm_num : (0:ℝ)<2)).trans_le h.1
  have hz : (0:ℤ)<m i := by exact_mod_cast hpos
  exact ⟨by exact_mod_cast (show (1:ℤ)≤m i by omega),h.2⟩

lemma weights_zero_off_box {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) {m : Fin 3 → ℤ} (hm : m∉box n) :
    NormalizedDyadicWeight.plus χ T d c n (latticePoint 3 1 m)=0 ∧
      NormalizedDyadicWeight.minus χ T d c n (latticePoint 3 1 m)=0 := by
  have hz : DyadicPoisson.value n (latticePoint 3 1 m)=0 := by
    by_contra hz
    exact hm (mem_box_of_value_ne_zero n hz)
  constructor <;> simp only [NormalizedDyadicWeight.plus,NormalizedDyadicWeight.minus,
    CompactCoupledWeight.integrated,CompactCoupledWeight.integrand,CompactCoupledWeight.spatial,
    NormalizedDyadicWeight.cutoff,hz,zero_mul,Complex.ofReal_zero,mul_zero,integral_zero]

lemma norm_twistedKloosterman_le {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (a b : ZMod (q*r)) :
    ‖twistedKloosterman χ a b‖ ≤ (q*r : ℕ) := by
  calc
    _ ≤ ∑ y : (ZMod (q*r))ˣ, ‖χ (toModulus q r (y : ZMod (q*r)))^2*
        ZMod.stdAddChar (a*(y : ZMod (q*r))+b*(↑(y⁻¹) : ZMod (q*r)))‖ := norm_sum_le _ _
    _ ≤ ∑ _y : (ZMod (q*r))ˣ, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul,norm_pow,AddChar.norm_apply,mul_one]
      exact pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
    _ = Fintype.card (ZMod (q*r))ˣ := by simp
    _ ≤ (q*r : ℕ) := by
      have h := Fintype.card_le_of_injective (fun y : (ZMod (q*r))ˣ => (y : ZMod (q*r))) Units.val_injective
      simpa only [ZMod.card] using (show (Fintype.card (ZMod (q*r))ˣ : ℝ)≤Fintype.card (ZMod (q*r)) by exact_mod_cast h)

lemma norm_weightPlus_le {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    ‖weightPlus (r:=r) χ m‖ ≤ (q*r : ℕ) := by
  rw [weightPlus,norm_mul,norm_mul]
  calc
    _ ≤ 1*1*((q*r : ℕ):ℝ) := by
      gcongr
      · exact χ.norm_le_one _
      · simpa only [starRingEnd_apply,norm_star] using χ.norm_le_one (toModulus q r (m 1*m 2))
      · exact norm_twistedKloosterman_le χ _ _
    _ = _ := by ring

lemma norm_weightMinus_le {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    ‖weightMinus (r:=r) χ m‖ ≤ (q*r : ℕ) := by
  rw [weightMinus_eq,norm_mul]
  calc
    _ ≤ 1*((q*r : ℕ):ℝ) := mul_le_mul (χ.norm_le_one _) (norm_weightPlus_le χ _)
      (norm_nonneg _) zero_le_one
    _ = _ := by ring

end DirichletWeylBound.PrimalBlockSupport
