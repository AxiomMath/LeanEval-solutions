module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
open Real Set MeasureTheory
namespace DirichletWeylBound.AnisotropicDyadicShell

@[expose] def box (W : ℝ) (n : ℕ) : Set ℝ := Icc (-((2:ℝ)^n*W)) ((2:ℝ)^n*W)
@[expose] def shell (W : ℝ) : ℕ → Set ℝ := disjointed (box W)

lemma box_mono {W : ℝ} (hW : 0≤W) : Monotone (box W) := by
  intro m n hmn y hy
  have h : (2:ℝ)^m*W≤2^n*W := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hW
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

lemma measurable_shell (W : ℝ) (n : ℕ) : MeasurableSet (shell W n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Icc) n

lemma shell_subset (W : ℝ) (n : ℕ) : shell W n⊆box W n := disjointed_subset _ _

lemma disjoint_shell (W : ℝ) : Pairwise (fun i j => Disjoint (shell W i) (shell W j)) := disjoint_disjointed _

lemma cover {W : ℝ} (hW : 0<W) : (⋃n,shell W n)=univ := by
  rw [shell,iUnion_disjointed]
  apply eq_univ_of_forall
  intro y
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|y|/W) (by norm_num : (1:ℝ)<2)
  exact mem_iUnion.mpr ⟨n,_root_.abs_le.mp ((div_lt_iff₀ hW).mp hn).le⟩

/-- The fourth-power scalar tail is uniformly small on every actual dyadic shell. -/
lemma tail {W : ℝ} (hW : 0<W) {n : ℕ} {y : ℝ} (hy : y∈shell W n) :
    1/(1+|y|/W)^4≤16/((2:ℝ)^n)^4 := by
  have h : (2:ℝ)^n≤2*(1+|y|/W) := by
    cases n with
    | zero => simp only [pow_zero]; nlinarith [div_nonneg (abs_nonneg y) hW.le]
    | succ n =>
      have he := (box_mono hW.le).disjointed_succ (i:=n) (by simp)
      have hy' : y∈box W (n+1) \ box W n := by simpa only [shell,Order.succ_eq_add_one] using he ▸ hy
      have hl : (2:ℝ)^n*W < |y| := lt_of_not_ge (fun hh=>hy'.2 (_root_.abs_le.mp hh))
      have hh := (lt_div_iff₀ hW).mpr hl
      rw [pow_succ]
      linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2^n) h 4
  simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num,one_mul] using hp

/-- For ε≤1 the finite-interval growth leaves a summable dyadic factor 4^-n. -/
lemma decay_growth {W ε : ℝ} (hW : 0≤W) (hε : ε≤1) (n : ℕ) :
    (16/((2:ℝ)^n)^4)*((2:ℝ)^n*W)^(1+ε)≤16*W^(1+ε)*(1/4:ℝ)^n := by
  rw [Real.mul_rpow (by positivity) hW]
  have hp : ((2:ℝ)^n)^(1+ε)≤((2:ℝ)^n)^2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (by linarith : 1+ε≤2)
  calc
    _ ≤ (16/((2:ℝ)^n)^4)*(((2:ℝ)^n)^2*W^(1+ε)) := by gcongr
    _ = 16*W^(1+ε)*(((2:ℝ)^n)^2/((2:ℝ)^n)^4) := by ring
    _ = _ := by
      have h2 : ((2:ℝ)^n)^2=(4:ℝ)^n := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
      have h4 : ((2:ℝ)^n)^4=(16:ℝ)^n := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
      rw [h2,h4,←div_pow];norm_num

end DirichletWeylBound.AnisotropicDyadicShell
