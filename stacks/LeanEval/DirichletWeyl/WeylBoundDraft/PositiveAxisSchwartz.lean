module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveAxisSchwartz
open Complex Set
open scoped Topology ContDiff SchwartzMap

lemma contDiffOn_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k f) (Ioi 0) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

lemma hasDerivAt_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((contDiffOn_iteratedDeriv hf k).differentiableOn (by simp)) x hx).differentiableAt
    (Ioi_mem_nhds hx) |>.hasDerivAt

def packet (f : ℝ→ℂ) (j : ℕ) (r : ℝ) : ℂ :=
  (Real.exp ((j:ℝ)*r):ℂ)*iteratedDeriv j f (Real.exp r)

def jet (f : ℝ→ℂ) : ℕ→ℕ→ℝ→ℂ
  | 0,j => packet f j
  | k+1,j => fun r => (j:ℂ)*jet f k j r+jet f k (j+1) r

lemma packet_norm (f : ℝ→ℂ) (j : ℕ) (r : ℝ) :
    ‖packet f j r‖=(Real.exp r)^j*‖iteratedDeriv j f (Real.exp r)‖ := by
  rw [packet,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_nat_mul]

lemma hasDerivAt_packet {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) (r : ℝ) :
    HasDerivAt (packet f j) ((j:ℂ)*packet f j r+packet f (j+1) r) r := by
  have he := ((Real.hasDerivAt_exp ((j:ℝ)*r)).comp r ((hasDerivAt_id r).const_mul (j:ℝ))).ofReal_comp
  have hf' := (hasDerivAt_iteratedDeriv hf j (Real.exp_pos r)).scomp r (Real.hasDerivAt_exp r)
  refine HasDerivAt.congr_deriv (f := packet f j) (he.mul hf') ?_
  simp only [packet,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,
    ofReal_mul,ofReal_natCast,Function.comp_apply,Complex.real_smul,mul_one]
  ring

lemma hasDerivAt_jet {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k j : ℕ) (r : ℝ) :
    HasDerivAt (jet f k j) (jet f (k+1) j r) r := by
  induction k generalizing j with
  | zero => exact hasDerivAt_packet hf j r
  | succ k ih => exact ((ih j).const_mul (j:ℂ)).add (ih (j+1))

lemma iteratedDeriv_packet {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k j : ℕ) :
    iteratedDeriv k (packet f j)=jet f k j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext r
    exact (hasDerivAt_jet hf k j r).deriv

lemma smooth_packet {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) :
    ContDiff ℝ ∞ (packet f j) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k hk
  rw [iteratedDeriv_packet hf]
  intro r
  exact (hasDerivAt_jet hf k j r).differentiableAt

lemma packet_decay {f : ℝ→ℂ} (j : ℕ) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hs : ∀x : ℝ,0<x → x≤1 →x^j*‖iteratedDeriv j f x‖≤A*x^(5/4:ℝ))
    (hl : ∀x : ℝ,0<x →x^j*‖iteratedDeriv j f x‖≤B*x^(-(1/2:ℝ))) (r : ℝ) :
    ‖packet f j r‖≤(A+B)*Real.exp (-|r|/2) := by
  rw [packet_norm]
  by_cases hr : 0≤r
  · have h := hl (Real.exp r) (Real.exp_pos r)
    rw [abs_of_nonneg hr]
    apply h.trans
    rw [Real.rpow_def_of_pos (Real.exp_pos r),Real.log_exp]
    have he : r*(-(1/2:ℝ))=-r/2 := by ring
    rw [he]
    gcongr
    linarith
  · have hr' : r≤0 := le_of_not_ge hr
    have h := hs (Real.exp r) (Real.exp_pos r) (by simpa using Real.exp_le_exp.mpr hr')
    rw [Real.rpow_def_of_pos (Real.exp_pos r),Real.log_exp] at h
    rw [abs_of_nonpos hr']
    apply h.trans
    apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    linarith

lemma polynomial_exp_bound (N : ℕ) (r : ℝ) :
    |r|^N*Real.exp (-|r|/2)≤(N.factorial:ℝ)*2^N := by
  have hp := Real.pow_div_factorial_le_exp (|r|/2) (by positivity) N
  have hp' : (|r|/2)^N≤(N.factorial:ℝ)*Real.exp (|r|/2) := by
    have hf : 0<(N.factorial:ℝ) := by positivity
    nlinarith [(div_le_iff₀ hf).mp hp]
  calc
    _ = 2^N*(|r|/2)^N*Real.exp (-|r|/2) := by
      rw [←mul_pow]
      congr 2
      ring
    _ ≤ 2^N*((N.factorial:ℝ)*Real.exp (|r|/2))*Real.exp (-|r|/2) := by gcongr
    _ = (N.factorial:ℝ)*2^N*(Real.exp (|r|/2)*Real.exp (-|r|/2)) := by ring
    _ = _ := by rw [←Real.exp_add,show |r|/2 + -|r|/2=0 by ring,Real.exp_zero,mul_one]

lemma weighted_packet {f : ℝ→ℂ}
    (hs : ∀j : ℕ,∃ A : ℝ,0≤A ∧ ∀x : ℝ,0<x → x≤1 →x^j*‖iteratedDeriv j f x‖≤A*x^(5/4:ℝ))
    (hl : ∀j : ℕ,∃ B : ℝ,0≤B ∧ ∀x : ℝ,0<x →x^j*‖iteratedDeriv j f x‖≤B*x^(-(1/2:ℝ)))
    (N j : ℕ) : ∃ C : ℝ,0≤C ∧ ∀r : ℝ,|r|^N*‖packet f j r‖≤C := by
  obtain ⟨A,hA,hAb⟩ := hs j
  obtain ⟨B,hB,hBb⟩ := hl j
  refine ⟨(A+B)*((N.factorial:ℝ)*2^N),by positivity,fun r => ?_⟩
  have h := mul_le_mul_of_nonneg_left (packet_decay j hA hB hAb hBb r) (pow_nonneg (abs_nonneg r) N)
  have h' := mul_le_mul_of_nonneg_left (polynomial_exp_bound N r) (add_nonneg hA hB)
  nlinarith

lemma weighted_jet {f : ℝ→ℂ}
    (hp : ∀N j : ℕ,∃ C : ℝ,0≤C ∧ ∀r : ℝ,|r|^N*‖packet f j r‖≤C)
    (N k j : ℕ) : ∃ C : ℝ,0≤C ∧ ∀r : ℝ,|r|^N*‖jet f k j r‖≤C := by
  induction k generalizing j with
  | zero => exact hp N j
  | succ k ih =>
    obtain ⟨A,hA,hAb⟩ := ih j
    obtain ⟨B,hB,hBb⟩ := ih (j+1)
    refine ⟨(j:ℝ)*A+B,by positivity,fun r => ?_⟩
    have ht : ‖jet f (k+1) j r‖≤(j:ℝ)*‖jet f k j r‖+‖jet f k (j+1) r‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_natCast])
    have h := mul_le_mul_of_nonneg_left ht (pow_nonneg (abs_nonneg r) N)
    nlinarith [hAb r,hBb r,mul_le_mul_of_nonneg_left (hAb r) (Nat.cast_nonneg j : (0:ℝ)≤j)]

def profile {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hs : ∀j : ℕ,∃ A : ℝ,0≤A ∧ ∀x : ℝ,0<x → x≤1 →x^j*‖iteratedDeriv j f x‖≤A*x^(5/4:ℝ))
    (hl : ∀j : ℕ,∃ B : ℝ,0≤B ∧ ∀x : ℝ,0<x →x^j*‖iteratedDeriv j f x‖≤B*x^(-(1/2:ℝ))) : 𝓢(ℝ,ℂ) where
  toFun := packet f 0
  smooth' := smooth_packet hf 0
  decay' N k := by
    obtain ⟨C,hC,hb⟩ := weighted_jet (weighted_packet hs hl) N k 0
    refine ⟨C,fun r => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_packet hf,Real.norm_eq_abs]
    exact hb r

lemma profile_apply {f : ℝ→ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hs : ∀j : ℕ,∃ A : ℝ,0≤A ∧ ∀x : ℝ,0<x → x≤1 →x^j*‖iteratedDeriv j f x‖≤A*x^(5/4:ℝ))
    (hl : ∀j : ℕ,∃ B : ℝ,0≤B ∧ ∀x : ℝ,0<x →x^j*‖iteratedDeriv j f x‖≤B*x^(-(1/2:ℝ))) (r : ℝ) :
    profile hf hs hl r=f (Real.exp r) := by
  change packet f 0 r=f (Real.exp r)
  simp [packet]

end DirichletWeylBound.PositiveAxisSchwartz
