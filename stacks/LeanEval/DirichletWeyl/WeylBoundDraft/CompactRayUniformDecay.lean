module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactRayUniformDecay
open Set

/-- Positive-height rays through a compact set preserve exponential decay uniformly,
including the bounded initial segment of each ray. -/
lemma bound {f : ℝ×ℝ→ℂ} {d : ℝ→ℝ×ℝ}
    (hf : ContinuousOn f {p | 0<p.2}) (hd : Continuous d)
    (hpos : ∀s,0<(d s).2) {K : Set ℝ} (hK : IsCompact K)
    {a C : ℝ} (ha : 0<a) (hC : 0<C)
    (hb : ∀x y : ℝ,1≤y → ‖f (x,y)‖≤C*Real.exp (-a*y)) :
    ∃c B : ℝ,0<c ∧ 0<B ∧ ∀s∈K,∀t : ℝ,1≤t →
      ‖f (t • d s)‖≤B*Real.exp (-c*t) := by
  by_cases he : K.Nonempty
  · obtain ⟨s₀,hs₀,hmin⟩ := hK.exists_isMinOn he hd.snd.continuousOn
    let m := (d s₀).2
    have hm : 0<m := hpos s₀
    let T := max 1 (1/m)
    have hT : 1≤T := le_max_left _ _
    have hmT : 1≤T*m := by
      have := le_max_right (1:ℝ) (1/m)
      exact (div_le_iff₀ hm).mp this
    let c := a*m
    have hc : 0<c := mul_pos ha hm
    have hcomp : ContinuousOn (fun p : ℝ×ℝ=>f (p.1 • d p.2)) (Icc 1 T ×ˢ K) := by
      apply hf.comp (continuous_fst.smul (hd.comp continuous_snd)).continuousOn
      intro p hp
      exact mul_pos (lt_of_lt_of_le zero_lt_one hp.1.1) (hpos p.2)
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcomp
    let D := max M 0+1
    have hD : 0<D := by dsimp [D];positivity
    refine ⟨c,D*Real.exp (c*T)+C,hc,by positivity,?_⟩
    intro s hs t ht
    by_cases htT : t≤T
    · have hbnd : ‖f (t • d s)‖≤D := (hM (t,s) ⟨⟨ht,htT⟩,hs⟩).trans (by dsimp [D];linarith [le_max_left M 0])
      have hexp : 1≤Real.exp (c*T)*Real.exp (-c*t) := by
        rw [←Real.exp_add,Real.one_le_exp_iff]
        nlinarith
      calc
        _≤D := hbnd
        _≤D*(Real.exp (c*T)*Real.exp (-c*t)) := le_mul_of_one_le_right hD.le hexp
        _≤(D*Real.exp (c*T)+C)*Real.exp (-c*t) := by
          nlinarith [Real.exp_pos (-c*t)]
    · have htm : 1≤t*m := hmT.trans (mul_le_mul_of_nonneg_right (le_of_not_ge htT) hm.le)
      have hym : m≤(d s).2 := hmin hs
      have hheight : 1≤(t • d s).2 := htm.trans (mul_le_mul_of_nonneg_left hym (by linarith))
      have hbnd := hb (t • d s).1 (t • d s).2 hheight
      rw [Prod.eta] at hbnd
      have hexp : Real.exp (-a*(t • d s).2)≤Real.exp (-c*t) := by
        apply Real.exp_le_exp.mpr
        change -a*(t*(d s).2)≤-(a*m)*t
        nlinarith [mul_le_mul_of_nonneg_left hym (show 0≤a*t by positivity)]
      exact hbnd.trans ((mul_le_mul_of_nonneg_left hexp hC.le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le))
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun s hs=>False.elim (he ⟨s,hs⟩)⟩

end DirichletWeylBound.CompactRayUniformDecay
