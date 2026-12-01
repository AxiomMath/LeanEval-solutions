module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenPeriodicReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLValueGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringGammaStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EvenPeriodicCriticalGrowth
open Complex

lemma reflected_ratio (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A) {s : ℂ}
    (hs : s.im≠0) :
    (Gammaℝ (2*s-1)/Gammaℝ (2*s))*ZMod.LFunction A (2*s-1)=
      (q:ℂ)^(1-2*s)*((Gammaℝ (2-2*s)/Gammaℝ (2*s))*ZMod.LFunction (ZMod.dft A) (2-2*s)) := by
  calc
    _ = (Gammaℝ (2*s-1)*ZMod.LFunction A (2*s-1))/Gammaℝ (2*s) := by ring
    _ = _ := by rw [EvenPeriodicReflection.reflected_numerator q A hA hs]; ring

lemma exists_bound (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A) :
    ∃ C : ℝ, 0<C ∧ ∀ σ t : ℝ, 1/2≤σ → σ≤3/4 → 1≤|t| →
      ‖(Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))-1)/Gammaℝ (2*((σ:ℂ)+I*(t:ℂ))))*
        ZMod.LFunction A (2*((σ:ℂ)+I*(t:ℂ))-1)‖≤C*(1+|t|)^2 := by
  obtain ⟨G,hG,hg,_⟩ := ScatteringGammaStrip.exists_gamma_strip_bound
  obtain ⟨D,hD,hd⟩ := PeriodicLGrowth.exists_regularized_bound q (ZMod.dft A)
  refine ⟨16*G*D,by positivity,?_⟩
  intro σ t hσ hσ1 ht
  let s : ℂ := (σ:ℂ)+I*(t:ℂ)
  let u : ℂ := 2-2*s
  have hi : s.im≠0 := by
    intro he
    have ht0 : t=0 := by simpa [s] using he
    norm_num [ht0] at ht
  have hun : 1≤‖u-1‖ := by
    have he := Complex.abs_im_le_norm (u-1)
    simp [u,s,abs_mul] at he
    linarith
  have hu1 : u≠1 := by intro he; norm_num [he] at hun
  have hn : ‖u‖≤1+2*|t| := by
    have he := Complex.norm_le_abs_re_add_abs_im u
    simp [u,s,abs_mul,abs_of_nonneg (by linarith : 0≤2-2*σ)] at he
    linarith
  have hL : ‖ZMod.LFunction (ZMod.dft A) u‖≤16*D*(1+|t|)^2 := by
    rw [PeriodicLValueGrowth.LFunction_eq_regularized q _ hu1,norm_div]
    calc
      _ ≤ ‖PeriodicLRegularized.regularized q (ZMod.dft A) u‖ := div_le_self (norm_nonneg _) hun
      _ ≤ D*(1+‖u‖)^2 := hd u (by simp [u,s]; linarith)
      _ ≤ D*(4*(1+|t|))^2 := by gcongr; linarith [abs_nonneg t]
      _ = _ := by ring
  have hq : ‖(q:ℂ)^(1-2*s)‖≤1 := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast q.pos : (0:ℝ)<q)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt q.pos))
    · simp [s]; linarith
  change ‖(Gammaℝ (2*s-1)/Gammaℝ (2*s))*ZMod.LFunction A (2*s-1)‖≤_
  rw [reflected_ratio q A hA hi,norm_mul,norm_mul]
  calc
    _ ≤ 1*(G*(16*D*(1+|t|)^2)) :=
      mul_le_mul hq (mul_le_mul (hg σ t hσ hσ1) hL (norm_nonneg _) (by linarith))
        (by positivity) (by norm_num)
    _ = _ := by ring

end DirichletWeylBound.EvenPeriodicCriticalGrowth
