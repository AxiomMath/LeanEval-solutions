module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPoleDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalConductorGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalSeparation
open Complex Real PrincipalDualRegularization

/-- The four genuine pole distances multiply before dividing the filled principal term. -/
lemma polarFactor_lower (s : Fin 4 → ℂ) {d : ℝ} (hd : 0≤d)
    (hs : ∀i,d≤‖s i-1‖) : d^4≤‖polarFactor s‖ := by
  rw [polarFactor,norm_prod]
  calc
    d^4 = ∏i : Fin 4,d := by simp
    _ ≤ ∏i : Fin 4,‖s i-1‖ := Finset.prod_le_prod₀ (fun _ _=>hd) (fun i _=>hs i)

/-- Uniform conductor growth away from all four actual polar planes. The distance remains explicit. -/
theorem exists_bound (a ε : ℝ) (ha : 1/2<a) (ha1 : a≤1) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(s : Fin 4 → ℂ),
      (∀i,a≤(s i).re) → ∀d : ℝ,0<d → (∀i,d≤‖s i-1‖) →
      ‖DualAllPrimes.principal χ s‖≤C*(q:ℝ)^(1-a+ε)*(1+‖s‖)^8/d^4 := by
  obtain ⟨C,hC,hb⟩ := PrincipalConductorGrowth.exists_regularized_bound a ε ha ha1 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ s hs d hd hdist
  have hn (i : Fin 4) : s i≠1 := by
    intro he
    have hi := hdist i
    rw [he,sub_self,norm_zero] at hi
    linarith
  rw [principal_eq_div χ s hn,norm_div]
  exact div_le_div₀ (by positivity) (hb q hq χ hχ s hs) (by positivity)
    (polarFactor_lower s hd.le hdist)

lemma shift_re (s : Fin 4 → ℂ) (y : ℝ) (i : Fin 4) :
    (CubicPhaseMellin.shift s y i).re=(s i).re := by
  fin_cases i <;> simp [CubicPhaseMellin.shift]

/-- The extra spectral variable adds at most |y| to the sup norm. -/
lemma norm_shift_le (s : Fin 4 → ℂ) (y : ℝ) :
    ‖CubicPhaseMellin.shift s y‖≤‖s‖+|y| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hy : ‖(y:ℂ)*I‖=|y| := by simp
  fin_cases i
  · exact (norm_sub_le _ _).trans (by rw [hy];exact add_le_add (norm_le_pi_norm s _) le_rfl)
  · exact (norm_sub_le _ _).trans (by rw [hy];exact add_le_add (norm_le_pi_norm s _) le_rfl)
  · exact (norm_sub_le _ _).trans (by rw [hy];exact add_le_add (norm_le_pi_norm s _) le_rfl)
  · exact (norm_add_le _ _).trans (by rw [hy];exact add_le_add (norm_le_pi_norm s _) le_rfl)

/-- Horizontal rectangles use |y|-R rather than the distance between vertical lines. -/
theorem exists_rectangle_bound (a ε : ℝ) (ha : 1/2<a) (ha1 : a≤1) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(s : Fin 4 → ℂ),
      (∀i,a≤(s i).re) → ∀R y : ℝ,(∀i,|(s i).im|≤R) → R < |y| →
      ‖DualAllPrimes.principal χ (CubicPhaseMellin.shift s y)‖≤
        C*(q:ℝ)^(1-a+ε)*(1+‖s‖+|y|)^8/(|y|-R)^4 := by
  obtain ⟨C,hC,hb⟩ := exists_bound a ε ha ha1 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ s hs R y him hy
  calc
    _ ≤ C*(q:ℝ)^(1-a+ε)*(1+‖CubicPhaseMellin.shift s y‖)^8/(|y|-R)^4 :=
      hb q hq χ hχ _ (fun i=>by rw [shift_re];exact hs i) _ (by linarith)
        (AnisotropicPoleDomain.norm_shift_ge s him)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith [norm_shift_le s y]

/-- Mixed endpoint lines remain uniformly separated from poles, even outside the finite transverse box. -/
lemma mixed_distance (s : Fin 4 → ℂ) {c : ℝ} (hc : 0≤c)
    (hs : ∀i,(s i).re=1-c ∨ (s i).re=1+c) (y : ℝ) (i : Fin 4) :
    c≤‖CubicPhaseMellin.shift s y i-1‖ := by
  have h := Complex.abs_re_le_norm (CubicPhaseMellin.shift s y i-1)
  rw [sub_re,shift_re,one_re] at h
  rcases hs i with hi|hi
  · rw [hi,sub_sub_cancel_left,abs_neg,abs_of_nonneg hc] at h
    exact h
  · rw [hi,add_sub_cancel_left,abs_of_nonneg hc] at h
    exact h

/-- An explicit polynomial estimate for every actual mixed vertical line, valid for all y. -/
theorem exists_mixed_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(s : Fin 4 → ℂ),
      (∀i,(s i).re=1-c ∨ (s i).re=1+c) → ∀y : ℝ,
      ‖DualAllPrimes.principal χ (CubicPhaseMellin.shift s y)‖≤
        C*(q:ℝ)^(c+ε)*(1+‖s‖+|y|)^8/c^4 := by
  obtain ⟨C,hC,hb⟩ := exists_bound (1-c) ε (by linarith) (by linarith) hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ s hs y
  have hre (i : Fin 4) : 1-c≤(CubicPhaseMellin.shift s y i).re := by
    rw [shift_re]
    rcases hs i with hi|hi
    · exact hi.ge
    · rw [hi];linarith
  have he : 1-(1-c)+ε=c+ε := by ring
  calc
    _ ≤ C*(q:ℝ)^(1-(1-c)+ε)*(1+‖CubicPhaseMellin.shift s y‖)^8/c^4 :=
      hb q hq χ hχ _ hre c hc (mixed_distance s hc.le hs y)
    _ ≤ _ := by
      rw [he]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith [norm_shift_le s y]

end DirichletWeylBound.AnisotropicPrincipalSeparation
