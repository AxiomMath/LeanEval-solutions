module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKSpatialJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.BesselKSpatialBounds

open Complex BesselKSpatialJets

/-- A single derivative recurrence does not increase a common adjacent-order bound. -/
theorem norm_K1_le (ν : ℂ) (x : ℝ) {E : ℝ}
    (hp : ‖BesselK.K (ν+1) x‖ ≤ E) (hm : ‖BesselK.K (ν-1) x‖ ≤ E) :
    ‖K1 ν x‖ ≤ E := by
  rw [K1,norm_div,norm_neg]
  norm_num only [norm_ofNat]
  have h := norm_add_le (BesselK.K (ν+1) x) (BesselK.K (ν-1) x)
  linarith

theorem norm_K2_le (ν : ℂ) (x : ℝ) {E : ℝ}
    (hp : ‖BesselK.K (ν+2) x‖ ≤ E) (h0 : ‖BesselK.K ν x‖ ≤ E)
    (hm : ‖BesselK.K (ν-2) x‖ ≤ E) : ‖K2 ν x‖ ≤ E := by
  rw [K2,norm_div]
  norm_num only [norm_ofNat]
  have h := (norm_add_le (BesselK.K (ν+2) x+2*BesselK.K ν x) (BesselK.K (ν-2) x)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_mul,norm_ofNat] at h
  linarith

/-- Bessel argument derivatives through order two have uniform exponential decay in vertical strips. -/
theorem uniform_K_jets {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → ∀ ν : ℂ, |ν.re| ≤ R →
      ‖BesselK.K ν x‖ ≤ B*Real.exp (-x/2) ∧
      ‖K1 ν x‖ ≤ B*Real.exp (-x/2) ∧ ‖K2 ν x‖ ≤ B*Real.exp (-x/2) := by
  obtain ⟨B,hB,h⟩ := BesselKFourierDecay.norm_K_exp_decay ha (R+2)
  refine ⟨B,hB,?_⟩
  intro x hx ν hν
  have shift : ∀ c : ℝ, |c| ≤ 2 → |(ν+(c : ℂ)).re| ≤ R+2 := by
    intro c hc
    simp only [add_re,ofReal_re]
    exact (abs_add_le _ _).trans (add_le_add hν hc)
  have hp1 : ‖BesselK.K (ν+1) x‖ ≤ B*Real.exp (-x/2) := by
    apply h x hx; simpa using shift 1 (by norm_num)
  have hm1 : ‖BesselK.K (ν-1) x‖ ≤ B*Real.exp (-x/2) := by
    apply h x hx; simpa [sub_eq_add_neg] using shift (-1) (by norm_num)
  have hp2 : ‖BesselK.K (ν+2) x‖ ≤ B*Real.exp (-x/2) := by
    apply h x hx; simpa using shift 2 (by norm_num)
  have hm2 : ‖BesselK.K (ν-2) x‖ ≤ B*Real.exp (-x/2) := by
    apply h x hx; simpa [sub_eq_add_neg] using shift (-2) (by norm_num)
  have h0 := h x hx ν (hν.trans (by linarith))
  exact ⟨h0,norm_K1_le ν x hp1 hm1,norm_K2_le ν x hp2 h0 hm2⟩

/-- The half-integral height powers needed for the three radial jets. -/
def heightJet (j : Fin 3) (y : ℝ) : ℂ := heightPower (1/2-(j : ℕ)) y

theorem compact_height_bound {a b : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j : Fin 3, ∀ y∈Set.Icc a b, ‖heightJet j y‖ ≤ L := by
  have hc : ∀ j : Fin 3, ContinuousOn (fun y => ‖heightJet j y‖) (Set.Icc a b) := by
    intro j
    exact ((continuousOn_heightPower _).mono (fun _ hy => ha.trans_le hy.1)).norm
  choose C hC using fun j : Fin 3 => (isCompact_Icc (a := a) (b := b)).bddAbove_image (hc j)
  refine ⟨∑ j : Fin 3, |C j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro j y hy
  exact ((hC j ⟨y,hy,rfl⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ j))

/-- The three genuine radial jets are packaged only after their derivative identities are proved. -/
def radialJet (ν : ℂ) (a y : ℝ) : Fin 3 → ℂ := ![radial ν a y,radial1 ν a y,radial2 ν a y]

theorem norm_radialJet_le (ν : ℂ) {a y L E : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hp : ∀ j : Fin 3, ‖heightJet j y‖ ≤ L)
    (hK : ‖BesselK.K ν (a*y)‖ ≤ E) (hK1 : ‖K1 ν (a*y)‖ ≤ E)
    (hK2 : ‖K2 ν (a*y)‖ ≤ E) (j : Fin 3) :
    ‖radialJet ν a y j‖ ≤ L*E*(1+a)^2 := by
  have hp0 : ‖heightPower (1/2) y‖ ≤ L := by simpa [heightJet] using hp 0
  have hp1 : ‖heightPower (-1/2) y‖ ≤ L := by convert hp 1 using 1; norm_num [heightJet]
  have hp2 : ‖heightPower (-3/2) y‖ ≤ L := by convert hp 2 using 1; norm_num [heightJet]
  have haC : ‖(a : ℂ)‖ = a := by simp [abs_of_nonneg ha]
  fin_cases j
  · change ‖radial ν a y‖ ≤ _
    rw [radial,norm_mul]
    apply (mul_le_mul hp0 hK (norm_nonneg _) hL).trans
    nlinarith [mul_nonneg hL hE,sq_nonneg a]
  · change ‖radial1 ν a y‖ ≤ _
    rw [radial1]
    calc
      _ ≤ ‖(1/2 : ℂ)*heightPower (-1/2) y*BesselK.K ν (a*y)‖+
          ‖(a : ℂ)*heightPower (1/2) y*K1 ν (a*y)‖ := norm_add_le _ _
      _ ≤ (1/2)*L*E+a*L*E := by
        simp only [norm_mul,norm_div,norm_one,norm_ofNat,haC]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hL hE,mul_nonneg ha (mul_nonneg hL hE),sq_nonneg a]
  · change ‖radial2 ν a y‖ ≤ _
    rw [radial2]
    calc
      _ ≤ ‖(-1/4 : ℂ)*heightPower (-3/2) y*BesselK.K ν (a*y)‖+
          ‖(a : ℂ)*heightPower (-1/2) y*K1 ν (a*y)‖+
          ‖(a : ℂ)^2*heightPower (1/2) y*K2 ν (a*y)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1/4)*L*E+a*L*E+a^2*L*E := by
        simp only [norm_mul,norm_div,norm_neg,norm_one,norm_ofNat,norm_pow,haC]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hL hE,mul_nonneg ha (mul_nonneg hL hE)]

/-- All radial jets have one polynomial-exponential frequency bound, uniform in the Bessel order. -/
theorem uniform_radial_jets {a b : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ ν : ℂ, |ν.re| ≤ R →
      ∀ y∈Set.Icc a b, ∀ j : Fin 3,
        ‖radialJet ν (2*Real.pi*N) y j‖ ≤ C*N^2*Real.exp (-(Real.pi*a)*N) := by
  obtain ⟨L,hL,hp⟩ := compact_height_bound (b := b) ha
  obtain ⟨B,hB,hK⟩ := uniform_K_jets (by positivity : 0 < 2*Real.pi*a) R
  refine ⟨L*B*(1+2*Real.pi)^2,by positivity,?_⟩
  intro N hN ν hν y hy j
  have hN0 : 0 ≤ N := by linarith
  have hy0 : 0 ≤ y := (ha.trans_le hy.1).le
  have harg : 2*Real.pi*a ≤ (2*Real.pi*N)*y := by
    have hny := mul_le_mul_of_nonneg_right hN hy0
    nlinarith [mul_le_mul_of_nonneg_left hny (show 0 ≤ 2*Real.pi by positivity),
      mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ 2*Real.pi by positivity)]
  obtain ⟨h0,h1,h2⟩ := hK _ harg ν hν
  have he : Real.exp (-((2*Real.pi*N)*y)/2) ≤ Real.exp (-(Real.pi*a)*N) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hy.1 (mul_nonneg Real.pi_pos.le hN0)]
  have hpow : (1+2*Real.pi*N)^2 ≤ ((1+2*Real.pi)*N)^2 := by gcongr; nlinarith
  apply (norm_radialJet_le ν (by positivity) hL (by positivity) (fun j => hp j y hy) h0 h1 h2 j).trans
  calc
    _ ≤ L*(B*Real.exp (-(Real.pi*a)*N))*((1+2*Real.pi)*N)^2 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.BesselKSpatialBounds
