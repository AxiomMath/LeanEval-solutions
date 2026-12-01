module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellBroadDensityMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOffResonantBroad
open ProductMellin SinhShellBroadDensityMass

/-- Actual broad profile multiplication preserves arbitrary off-resonant saving for every z jet. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ) :
    ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      ‖iteratedFDeriv ℝ J (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  classical
  obtain ⟨K,hK,hden⟩ := SinhShellOffResonantDensity.exists_bound
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  let W := UniformLogProfileOperations.mellinWeight F ρ
  choose C hC hb using fun k : Fin (J+1)=>hden M N k.val j l m
  let B := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _=>(hC k).le)
    dsimp [B];linarith only [hh]
  have hCB (k : Fin (J+1)) : C k≤B := by
    have hh := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ k)
    dsimp [B];linarith only [hh]
  obtain ⟨D,hD,hd⟩ := W.jets J
  let g : Space 4→ℝ := fun z=>(Real.exp (z 3)/2)^(-3/2:ℝ)
  have hg : Continuous g := ((Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3)).div_const 2).rpow_const
    (fun z=>Or.inl (by positivity : Real.exp (z 3)/2≠0))
  obtain ⟨E,hE⟩ := W.compact.exists_bound_of_continuousOn hg.continuousOn
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨2^J*D*B*(|E|+1),by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hr hr1 hR hoff
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  let G := SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a
  have hG : ContDiff ℝ ∞ G := (SinhShellDensityFrequency.smooth χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a).comp (contDiff_id.prodMk contDiff_const)
  by_cases hz : z∈W.supportSet
  · let A := B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N
    have hj (k : ℕ)(hk : k≤J) : ‖iteratedFDeriv ℝ k G z‖≤A := by
      let i : Fin (J+1) := ⟨k,by omega⟩
      exact (hb i χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hr hr1 hR hoff).trans
        (by dsimp [A];gcongr;exact hCB i)
    have hprod : ‖iteratedFDeriv ℝ J (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤2^J*D*A := by
      apply (norm_iteratedFDeriv_mul_le (W.smooth p) hG z (n:=J) (by simp)).trans
      have hsum : (∑i∈Finset.range (J+1),(J.choose i:ℝ))=2^J := by exact_mod_cast Nat.sum_range_choose J
      calc
        _ ≤ ∑i∈Finset.range (J+1),(J.choose i:ℝ)*D*A := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          · exact hd p i (by have := Finset.mem_range.mp hi;omega) z hz
          · exact hj (J-i) (by omega)
        _ = _ := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum]
    have hgz : g z≤|E|+1 := by
      have hh := hE z hz
      exact (le_abs_self (g z)).trans ((by simpa only [Real.norm_eq_abs] using hh : |g z|≤E).trans (by linarith only [le_abs_self E]))
    have hscale : (Real.exp (u+z 3)/2)^(-3/2:ℝ)=(Real.exp u)^(-3/2:ℝ)*g z := by
      rw [Real.exp_add,show Real.exp u*Real.exp (z 3)/2=Real.exp u*(Real.exp (z 3)/2) by ring,
        Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    apply hprod.trans
    dsimp only [A]
    rw [hscale]
    calc
      _ = (2^J*D*B*g z)*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by ring
      _ ≤ _ := by gcongr
  · have he : iteratedFDeriv ℝ J (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z=0 := by
      have hsupp : tsupport (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a)⊆W.supportSet :=
        tsupport_mul_subset_left.trans (W.support p)
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset J hn))
    rw [he,norm_zero]
    positivity

/-- Actual compact-z derivative integrals retain genuine small-y and upper-y nonstationary saving. -/
theorem exists_integral_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ) :
    ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      Integrable (iteratedFDeriv ℝ J (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a)) ∧
      (∫z : Space 4,‖iteratedFDeriv ℝ J (weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖)≤
        C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  obtain ⟨K,hK,hall⟩ := exists_bound F ρ
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  obtain ⟨C,hC,hb⟩ := hall M N J j l m
  let V := (volume F.supportSet).toReal
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro p q χ σ s T Δ b Y₁ Y₂ u r R y a hσ hs hΔ hDT hbt hr hr1 hR hoff
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  let f := weighted F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a
  let A := C*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N
  have hA : 0≤A := by dsimp [A];positivity
  have hf : ContDiff ℝ ∞ f := (smooth F p ρ χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a).comp (contDiff_id.prodMk contDiff_const)
  have ht : tsupport f⊆F.supportSet := support F p ρ χ j l m σ s T Δ b Y₁ Y₂ u r R y a
  have hc : HasCompactSupport f := F.compact.of_isClosed_subset isClosed_closure ht
  have hi : Integrable (iteratedFDeriv ℝ J f) :=
    (hf.iteratedFDeriv_right (by simp : ∞+J≤∞)).continuous.integrable_of_hasCompactSupport (hc.iteratedFDeriv J)
  have hz (z : Space 4)(hz : z∉F.supportSet) : iteratedFDeriv ℝ J f z=0 := by
    by_contra hn
    exact hz (ht (support_iteratedFDeriv_subset J hn))
  refine ⟨hi,?_⟩
  calc
    _ = ∫z in F.supportSet,‖iteratedFDeriv ℝ J f z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hn=>by rw [hz z hn,norm_zero])).symm
    _ ≤ ∫_z : Space 4 in F.supportSet,A := by
      apply setIntegral_mono_on hi.norm.integrableOn (integrableOn_const F.compact.measure_lt_top.ne) F.compact.measurableSet
      intro z _
      exact hb p χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hr hr1 hR hoff
    _ = V*A := by rw [setIntegral_const,smul_eq_mul];rfl
    _ ≤ (V+1)*A := mul_le_mul_of_nonneg_right (by linarith) hA
    _ = _ := by dsimp [A];ring

end DirichletWeylBound.SinhShellOffResonantBroad
