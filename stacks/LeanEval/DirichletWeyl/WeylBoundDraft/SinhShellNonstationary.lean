module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSupportIBP

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellNonstationary
open SinhShellSignedPhase

/-- Uniform arbitrary decay outside the actual signed MINUS shell resonance. -/
theorem exists_bound : ∃K : ℝ,1≤K ∧ ∀N : ℕ,∃C : ℝ,0<C ∧
    ∀a : ℝ→ℂ,ContDiff ℝ ∞ a → Function.support a⊆Icc (1/2:ℝ) 2 →
    ∀T b y r A : ℝ,0≤T → |b|=T → r∈Icc (0:ℝ) (1/2) → 0<T*r+|y| → 0≤A →
    (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
    (∀n≤N,∀w∈Icc (1/2:ℝ) 2,‖iteratedDeriv n a w‖≤A) →
    ‖∫w : ℝ,a w*Complex.exp ((phase b y r w:ℂ)*I)‖≤C*A/(T*r+|y|)^N := by
  obtain ⟨K,hK,hgap⟩ := exists_gap
  refine ⟨K,hK,?_⟩
  intro N
  obtain ⟨D,hD,hd⟩ := SinhShellReciprocal.exists_jets N K
  let C : ℝ := 4*CompactPartialIBP.jetConstant N 0 D+1
  have hD0 : 0≤D := by linarith only [hD]
  have hJC := CompactPartialIBP.jetConstant_nonneg N 0 hD0
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha hs T b y r A hT hbt hr hH hA hout haB
  let H := T*r+|y|
  let B := b*r/H
  let Y := y/H
  let c := SinhShellReciprocal.coefficient K r B Y
  have hK0 : 0<K := by linarith only [hK]
  have hB : |B|≤1 := by
    dsimp [B,H]
    rw [abs_div,abs_mul,hbt,abs_of_nonneg hr.1,abs_of_pos hH]
    apply (div_le_one hH).mpr
    linarith only [abs_nonneg y]
  have hY : |Y|≤1 := by
    dsimp [Y,H]
    rw [abs_div,abs_of_pos hH]
    exact (div_le_one hH).mpr (le_add_of_nonneg_left (mul_nonneg hT hr.1))
  have hc := SinhShellReciprocal.smooth K r B Y
  have hphase := SinhShellSignedPhase.smooth b y r
  have hcs (w : ℝ)(hw : w∈tsupport a) : c w*((deriv (phase b y r) w:ℝ):ℂ)=(H:ℂ) := by
    have hws := closure_minimal hs isClosed_Icc hw
    have hn : -2*B-Y*SinhShellMellinPhase.kernel (r,w)=deriv (phase b y r) w/H := by
      rw [derivative (by linarith only [hws.1] : 1/4<w)]
      dsimp [B,Y]
      ring
    have hg := hgap T b y r hT hbt hr hout w hws
    have hh : 1/2≤|(2*K)*(-2*B-Y*SinhShellMellinPhase.kernel (r,w))| := by
      rw [hn,abs_mul,abs_of_pos (by positivity : 0<2*K),abs_div,abs_of_pos hH]
      have hg' := (div_le_iff₀ (by positivity : 0<4*K)).mp hg
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hH).mpr
      nlinarith only [hg']
    have hi := SinhShellReciprocal.identity hh
    rw [hn,Complex.ofReal_div,←mul_div_assoc] at hi
    change c w*((deriv (phase b y r) w:ℝ):ℂ)/(H:ℂ)=1 at hi
    exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hH.ne')).mp hi
  have hb := CarrierSupportIBP.norm_integral_le N 1 H D A (by norm_num : (1/2:ℝ)≤2)
    hphase hc ha hs hD0 hA (hd r hr B Y hB hY) haB hcs (by simpa only [one_mul] using hH.ne')
  have he : CompactPartialIBP.J 0 1 (phase b y r) c a=
      ∫w : ℝ,a w*Complex.exp ((phase b y r w:ℂ)*I) := by
    unfold CompactPartialIBP.J CompactPartialIBP.jet CompactPartialIBP.osc
    simp only [Complex.ofReal_one,mul_one]
    congr 1
    funext w
    rw [mul_comm]
    congr 2
    ring
  rw [he,one_mul,abs_of_pos hH] at hb
  apply hb.trans
  dsimp [C]
  gcongr
  nlinarith only [hJC]

/-- Exact transfer back to the original phase; only a unit-modulus constant was removed. -/
lemma norm_original {a : ℝ→ℂ}(hs : Function.support a⊆Icc (1/2:ℝ) 2)
    {r : ℝ}(hr : 0<r)(b y : ℝ) :
    ‖∫w : ℝ,a w*Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I)‖=
      ‖∫w : ℝ,a w*Complex.exp ((phase b y r w:ℂ)*I)‖ := by
  let z : ℂ := Complex.exp (((-2*y*Real.log r:ℝ):ℂ)*I)
  have he (w : ℝ) : a w*Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I)=
      z*(a w*Complex.exp ((phase b y r w:ℂ)*I)) := by
    by_cases ha : a w=0
    · simp only [ha,zero_mul,mul_zero]
    · have hw := hs ha
      have hx : ((SinhResidualPhase.phase (-b) y (r*w):ℝ):ℂ)*I=
          (((-2*y*Real.log r:ℝ):ℂ)*I)+((phase b y r w:ℝ):ℂ)*I := by
        rw [original hr (by linarith only [hw.1] : 1/4≤w)]
        push_cast
        ring
      rw [hx,Complex.exp_add]
      dsimp [z]
      ring
  simp_rw [he]
  rw [integral_const_mul,norm_mul]
  have hz : ‖z‖=1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    simp
  rw [hz,one_mul]

end DirichletWeylBound.SinhShellNonstationary
