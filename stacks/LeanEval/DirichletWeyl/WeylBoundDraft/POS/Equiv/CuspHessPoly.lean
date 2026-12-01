module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

/-!
# A calculus of "polynomial-type" families with derivative control

For a family `f i : ℂ → ℝ`, `Pol s X r j m f` says: on `s`, `|f i ζ| ≤ K (Im ζ)⁻ʲ (1 + X i ζ)ᵐ` uniformly in `i`,
and (if `r > 0`) `f i` has real partial derivatives `fx, fy` in the same class `(r-1, j+1, m+1)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit

/-- The real-linear map `h ↦ u Re h + v Im h`. -/
def pd (u v : ℝ) : ℂ →L[ℝ] ℝ := u • Complex.reCLM + v • Complex.imCLM

lemma pd_apply (u v : ℝ) (h : ℂ) : pd u v h = u * h.re + v * h.im := by
  simp [pd]

lemma pd_add (u v u' v' : ℝ) : pd u v + pd u' v' = pd (u + u') (v + v') := by
  ext h <;> simp [pd_apply] <;> ring

lemma pd_smul (c u v : ℝ) : c • pd u v = pd (c * u) (c * v) := by
  ext h <;> simp [pd_apply] <;> ring

lemma pd_zero : pd 0 0 = 0 := by ext h <;> simp [pd_apply]

lemma norm_pd_le (u v : ℝ) : ‖pd u v‖ ≤ |u| + |v| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [pd_apply]
  have h1 := Complex.abs_re_le_norm h
  have h2 := Complex.abs_im_le_norm h
  calc ‖u * h.re + v * h.im‖ ≤ |u * h.re| + |v * h.im| := by
        simpa [Real.norm_eq_abs] using abs_add_le (u * h.re) (v * h.im)
    _ ≤ |u| * ‖h‖ + |v| * ‖h‖ := by
        rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

lemma hasFDerivAt_re (ζ : ℂ) : HasFDerivAt (fun ζ : ℂ => ζ.re) (pd 1 0) ζ := by
  have : pd 1 0 = Complex.reCLM := by ext h <;> simp [pd_apply]
  rw [this]; exact Complex.reCLM.hasFDerivAt

lemma hasFDerivAt_im (ζ : ℂ) : HasFDerivAt (fun ζ : ℂ => ζ.im) (pd 0 1) ζ := by
  have : pd 0 1 = Complex.imCLM := by ext h <;> simp [pd_apply]
  rw [this]; exact Complex.imCLM.hasFDerivAt

lemma hasFDerivAt_const_pd (c : ℝ) (ζ : ℂ) : HasFDerivAt (fun _ : ℂ => c) (pd 0 0) ζ := by
  rw [pd_zero]; exact hasFDerivAt_const c ζ

lemma HasFDerivAt.mul_pd {f g : ℂ → ℝ} {ζ : ℂ} {a b c d : ℝ} (hf : HasFDerivAt f (pd a b) ζ)
    (hg : HasFDerivAt g (pd c d) ζ) :
    HasFDerivAt (fun ζ => f ζ * g ζ) (pd (f ζ * c + g ζ * a) (f ζ * d + g ζ * b)) ζ := by
  refine (hf.mul hg).congr_fderiv ?_
  rw [pd_smul, pd_smul, pd_add]

lemma HasFDerivAt.add_pd {f g : ℂ → ℝ} {ζ : ℂ} {a b c d : ℝ} (hf : HasFDerivAt f (pd a b) ζ)
    (hg : HasFDerivAt g (pd c d) ζ) :
    HasFDerivAt (fun ζ => f ζ + g ζ) (pd (a + c) (b + d)) ζ := by
  rw [← pd_add]; exact hf.add hg

lemma HasFDerivAt.smul_pd {f : ℂ → ℝ} {ζ : ℂ} {a b : ℝ} (c : ℝ) (hf : HasFDerivAt f (pd a b) ζ) :
    HasFDerivAt (fun ζ => c * f ζ) (pd (c * a) (c * b)) ζ := by
  rw [← pd_smul]; exact hf.const_mul c

lemma HasFDerivAt.neg_exp_pd {f : ℂ → ℝ} {ζ : ℂ} {a b : ℝ} (hf : HasFDerivAt f (pd a b) ζ) :
    HasFDerivAt (fun ζ => Real.exp (-f ζ)) (pd (-(a * Real.exp (-f ζ))) (-(b * Real.exp (-f ζ)))) ζ := by
  have := (Real.hasDerivAt_exp (-f ζ)).comp_hasFDerivAt ζ hf.neg
  refine this.congr_fderiv ?_
  have e : pd (-(a * Real.exp (-f ζ))) (-(b * Real.exp (-f ζ))) =
      Real.exp (-f ζ) • (-pd a b) := by
    ext h <;> simp [pd_apply] <;> ring
  rw [e]

variable {ι : Type*} (s : Set ℂ) (X : ι → ℂ → ℝ)

/-- Polynomial-type class. -/
def Pol : ℕ → ℕ → ℕ → (ι → ℂ → ℝ) → Prop
  | 0, j, m, f => ∃ K : ℝ, 0 ≤ K ∧ (∀ i, ContinuousOn (f i) s) ∧
      ∀ i, ∀ ζ ∈ s, |f i ζ| ≤ K * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m
  | r + 1, j, m, f => Pol r j m f ∧ ∃ fx fy : ι → ℂ → ℝ,
      (∀ i, ∀ ζ ∈ s, HasFDerivAt (f i) (pd (fx i ζ) (fy i ζ)) ζ) ∧
      Pol r (j + 1) (m + 1) fx ∧ Pol r (j + 1) (m + 1) fy

/-- Exponentially weighted class. -/
def Ex : ℕ → ℕ → ℕ → (ι → ℂ → ℝ) → Prop
  | 0, j, m, f => ∃ K : ℝ, 0 ≤ K ∧
      ∀ i, ∀ ζ ∈ s, |f i ζ| ≤ K * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m * Real.exp (-X i ζ)
  | r + 1, j, m, f => Ex r j m f ∧ ∃ fx fy : ι → ℂ → ℝ,
      (∀ i, ∀ ζ ∈ s, HasFDerivAt (f i) (pd (fx i ζ) (fy i ζ)) ζ) ∧
      Ex r (j + 1) (m + 3) fx ∧ Ex r (j + 1) (m + 3) fy

variable {s X}

lemma Pol.proj {r j m : ℕ} {f : ι → ℂ → ℝ} (h : Pol s X (r + 1) j m f) : Pol s X r j m f := h.1

lemma Pol.le {r : ℕ} : ∀ {r' j m : ℕ} {f : ι → ℂ → ℝ}, r' ≤ r → Pol s X r j m f → Pol s X r' j m f := by
  induction r with
  | zero => intro r' j m f h hf; obtain rfl : r' = 0 := by omega
            exact hf
  | succ r ih =>
    intro r' j m f h hf
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact hf
    · exact ih (by omega) hf.1

lemma Pol.mono (hX : ∀ i, ∀ ζ ∈ s, 0 ≤ X i ζ) (hs : ∀ ζ ∈ s, 0 < ζ.im) :
    ∀ {r j m : ℕ} {f : ι → ℂ → ℝ}, Pol s X r j m f → Pol s X r j (m + 1) f := by
  intro r
  induction r with
  | zero =>
    rintro j m f ⟨K, hK, hc, hb⟩
    refine ⟨K, hK, hc, fun i ζ hζ => (hb i ζ hζ).trans ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + X i ζ := by linarith [hX i ζ hζ]
    have h0 : (0 : ℝ) ≤ K * ((ζ.im)⁻¹) ^ j := by
      have := hs ζ hζ
      positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ m)) h0
  | succ r ih =>
    rintro j m f ⟨h0, fx, fy, hd, hx, hy⟩
    exact ⟨ih h0, fx, fy, hd, ih hx, ih hy⟩

lemma Pol.zero (r j m : ℕ) : Pol s X r j m (fun _ _ => (0 : ℝ)) := by
  induction r generalizing j m with
  | zero => exact ⟨0, le_rfl, fun _ => continuousOn_const, by intros; simp⟩
  | succ r ih =>
    refine ⟨ih j m, fun _ _ => 0, fun _ _ => 0, fun i ζ _ => ?_, ih _ _, ih _ _⟩
    simpa [pd_zero] using hasFDerivAt_const (0 : ℝ) ζ

lemma Pol.add : ∀ {r j m : ℕ} {f g : ι → ℂ → ℝ}, Pol s X r j m f → Pol s X r j m g →
    Pol s X r j m (fun i ζ => f i ζ + g i ζ) := by
  intro r
  induction r with
  | zero =>
    rintro j m f g ⟨K, hK, hc, hb⟩ ⟨K', hK', hc', hb'⟩
    refine ⟨K + K', add_nonneg hK hK', fun i => (hc i).add (hc' i), fun i ζ hζ => ?_⟩
    calc |f i ζ + g i ζ| ≤ |f i ζ| + |g i ζ| := abs_add_le _ _
      _ ≤ K * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m + K' * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m :=
          add_le_add (hb i ζ hζ) (hb' i ζ hζ)
      _ = _ := by ring
  | succ r ih =>
    rintro j m f g ⟨h0, fx, fy, hd, hx, hy⟩ ⟨h0', gx, gy, hd', hx', hy'⟩
    exact ⟨ih h0 h0', fun i ζ => fx i ζ + gx i ζ, fun i ζ => fy i ζ + gy i ζ,
      fun i ζ hζ => HasFDerivAt.add_pd (hd i ζ hζ) (hd' i ζ hζ), ih hx hx', ih hy hy'⟩

lemma Pol.smulFam (c : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C)
    (hs : ∀ ζ ∈ s, 0 < ζ.im) (hX : ∀ i, ∀ ζ ∈ s, 0 ≤ X i ζ) :
    ∀ {r j m : ℕ} {f : ι → ℂ → ℝ}, Pol s X r j m f → Pol s X r j m (fun i ζ => c i * f i ζ) := by
  intro r
  induction r with
  | zero =>
    rintro j m f ⟨K, hK, hcont, hb⟩
    refine ⟨C * K, mul_nonneg hC hK, fun i => continuousOn_const.mul (hcont i), fun i ζ hζ => ?_⟩
    rw [abs_mul]
    calc |c i| * |f i ζ| ≤ C * (K * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m) :=
          mul_le_mul (hc i) (hb i ζ hζ) (abs_nonneg _) hC
      _ = _ := by ring
  | succ r ih =>
    rintro j m f ⟨h0, fx, fy, hd, hx, hy⟩
    exact ⟨ih h0, fun i ζ => c i * fx i ζ, fun i ζ => c i * fy i ζ,
      fun i ζ hζ => HasFDerivAt.smul_pd (c i) (hd i ζ hζ), ih hx, ih hy⟩

lemma Pol.const (c : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) (r : ℕ) :
    Pol s X r 0 0 (fun i _ => c i) := by
  induction r with
  | zero =>
    refine ⟨C, hC, fun _ => continuousOn_const, fun i ζ _ => ?_⟩
    simpa using hc i
  | succ r ih =>
    refine ⟨ih, fun _ _ => 0, fun _ _ => 0, fun i ζ _ => ?_, Pol.zero _ _ _, Pol.zero _ _ _⟩
    simpa [pd_zero] using hasFDerivAt_const (c i) ζ

lemma Pol.mul (hs : ∀ ζ ∈ s, 0 < ζ.im) (hX : ∀ i, ∀ ζ ∈ s, 0 ≤ X i ζ) :
    ∀ {r j m j' m' : ℕ} {f g : ι → ℂ → ℝ}, Pol s X r j m f → Pol s X r j' m' g →
      Pol s X r (j + j') (m + m') (fun i ζ => f i ζ * g i ζ) := by
  intro r
  induction r with
  | zero =>
    rintro j m j' m' f g ⟨K, hK, hc, hb⟩ ⟨K', hK', hc', hb'⟩
    refine ⟨K * K', mul_nonneg hK hK', fun i => (hc i).mul (hc' i), fun i ζ hζ => ?_⟩
    have hy := hs ζ hζ
    have hx := hX i ζ hζ
    rw [abs_mul]
    calc |f i ζ| * |g i ζ| ≤ (K * ((ζ.im)⁻¹) ^ j * (1 + X i ζ) ^ m) *
          (K' * ((ζ.im)⁻¹) ^ j' * (1 + X i ζ) ^ m') :=
          mul_le_mul (hb i ζ hζ) (hb' i ζ hζ) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
  | succ r ih =>
    rintro j m j' m' f g ⟨h0, fx, fy, hd, hx, hy⟩ ⟨h0', gx, gy, hd', hx', hy'⟩
    refine ⟨ih h0 h0', fun i ζ => f i ζ * gx i ζ + fx i ζ * g i ζ,
      fun i ζ => f i ζ * gy i ζ + fy i ζ * g i ζ,
      fun i ζ hζ => by
        have := HasFDerivAt.mul_pd (hd i ζ hζ) (hd' i ζ hζ)
        simpa only [mul_comm (g i ζ)] using this, ?_, ?_⟩
    · have a1 := ih h0 hx'
      have a2 := ih hx h0'
      rw [show j + (j' + 1) = j + j' + 1 by omega, show m + (m' + 1) = m + m' + 1 by omega] at a1
      rw [show j + 1 + j' = j + j' + 1 by omega, show m + 1 + m' = m + m' + 1 by omega] at a2
      exact a1.add a2
    · have a1 := ih h0 hy'
      have a2 := ih hy h0'
      rw [show j + (j' + 1) = j + j' + 1 by omega, show m + (m' + 1) = m + m' + 1 by omega] at a1
      rw [show j + 1 + j' = j + j' + 1 by omega, show m + 1 + m' = m + m' + 1 by omega] at a2
      exact a1.add a2

lemma Pol.monoN (hX : ∀ i, ∀ ζ ∈ s, 0 ≤ X i ζ) (hs : ∀ ζ ∈ s, 0 < ζ.im) {r j m : ℕ}
    {f : ι → ℂ → ℝ} (h : Pol s X r j m f) (k : ℕ) : Pol s X r j (m + k) f := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact Pol.mono hX hs ih

lemma Pol.contDiffAt (hso : IsOpen s) :
    ∀ {r j m : ℕ} {f : ι → ℂ → ℝ}, Pol s X r j m f → ∀ i, ∀ ζ ∈ s,
      ContDiffAt ℝ (r : WithTop ℕ∞) (f i) ζ := by
  intro r
  induction r with
  | zero =>
    rintro j m f ⟨K, hK, hc, hb⟩ i ζ hζ
    exact contDiffAt_zero.mpr ⟨s, hso.mem_nhds hζ, hc i⟩
  | succ r ih =>
    rintro j m f ⟨h0, fx, fy, hd, hx, hy⟩ i ζ hζ
    have := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := r) (f := f i) (x := ζ)
    push_cast
    rw [this]
    refine ⟨fun ζ => pd (fx i ζ) (fy i ζ), ⟨s, hso.mem_nhds hζ, fun x hx => hd i x hx⟩, ?_⟩
    exact ((ih hx i ζ hζ).smul contDiffAt_const).add ((ih hy i ζ hζ).smul contDiffAt_const)

lemma pd_congr {u v u' v' : ℝ} (h1 : u = u') (h2 : v = v') : pd u v = pd u' v' := by
  subst h1 h2; rfl

lemma Pol.mul_exp (hs : ∀ ζ ∈ s, 0 < ζ.im) (hX : ∀ i, ∀ ζ ∈ s, 0 ≤ X i ζ)
    (hXp : ∀ r, Pol s X r 0 2 X) :
    ∀ {r j m : ℕ} {P : ι → ℂ → ℝ}, Pol s X r j m P →
      Ex s X r j m (fun i ζ => P i ζ * Real.exp (-X i ζ)) := by
  intro r
  induction r with
  | zero =>
    rintro j m P ⟨K, hK, hc, hb⟩
    refine ⟨K, hK, fun i ζ hζ => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hb i ζ hζ) (Real.exp_pos _).le
  | succ r ih =>
    rintro j m P ⟨h0, Px, Py, hd, hx, hy⟩
    obtain ⟨hX0, Xx, Xy, hXd, hXx, hXy⟩ := hXp (r + 1)
    have key : ∀ (Pa Xa : ι → ℂ → ℝ), Pol s X r (j + 1) (m + 1) Pa → Pol s X r (0 + 1) (2 + 1) Xa →
        Ex s X r (j + 1) (m + 3) (fun i ζ => (Pa i ζ + (-1) * (P i ζ * Xa i ζ)) * Real.exp (-X i ζ)) := by
      intro Pa Xa hPa hXa
      refine ih ?_
      have a1 : Pol s X r (j + 1) (m + 3) Pa := by
        have := Pol.monoN hX hs hPa 2
        simpa [add_assoc] using this
      have a2 := Pol.mul hs hX h0 hXa
      rw [show j + (0 + 1) = j + 1 by omega, show m + (2 + 1) = m + 3 by omega] at a2
      exact a1.add (Pol.smulFam (fun _ => (-1 : ℝ)) zero_le_one (by simp) hs hX a2)
    refine ⟨ih h0, fun i ζ => (Px i ζ + (-1) * (P i ζ * Xx i ζ)) * Real.exp (-X i ζ),
      fun i ζ => (Py i ζ + (-1) * (P i ζ * Xy i ζ)) * Real.exp (-X i ζ), fun i ζ hζ => ?_,
      key Px Xx hx hXx, key Py Xy hy hXy⟩
    have := HasFDerivAt.mul_pd (hd i ζ hζ) (HasFDerivAt.neg_exp_pd (hXd i ζ hζ))
    refine this.congr_fderiv (pd_congr ?_ ?_) <;> ring

lemma Pol.cast {r j j' m m' : ℕ} {f : ι → ℂ → ℝ} (hj : j = j') (hm : m = m') (h : Pol s X r j m f) :
    Pol s X r j' m' f := by
  subst hj hm; exact h

/-! ### The generators -/

section Gen

variable (P0 P1 P2 σ : ι → ℝ)

/-- `σ (P₀ - x P₂)`. -/
def gA (i : ι) (ζ : ℂ) : ℝ := σ i * (P0 i + (-P2 i) * ζ.re)
/-- `P₁ + 2 x P₀ - x² P₂`. -/
def gS (i : ι) (ζ : ℂ) : ℝ := P1 i + (2 * P0 i) * ζ.re + (-P2 i) * (ζ.re * ζ.re)
/-- `σ s / y`. -/
def gB1 (i : ι) (ζ : ℂ) : ℝ := σ i * (gS P0 P1 P2 i ζ * ζ.im⁻¹)
/-- `σ y P₂`. -/
def gB2 (i : ι) (ζ : ℂ) : ℝ := σ i * (P2 i * ζ.im)
/-- `A² + B₁²/2 + B₂²/2`. -/
def gX (i : ι) (ζ : ℂ) : ℝ :=
  gA P0 P2 σ i ζ * gA P0 P2 σ i ζ + (1 / 2) * (gB1 P0 P1 P2 σ i ζ * gB1 P0 P1 P2 σ i ζ) +
    (1 / 2) * (gB2 P2 σ i ζ * gB2 P2 σ i ζ)
/-- `1 / y`. -/
def gY (_ : ι) (ζ : ℂ) : ℝ := ζ.im⁻¹

lemma gX_nonneg (i : ι) (ζ : ℂ) : 0 ≤ gX P0 P1 P2 σ i ζ := by
  unfold gX
  nlinarith [mul_self_nonneg (gA P0 P2 σ i ζ), mul_self_nonneg (gB1 P0 P1 P2 σ i ζ), mul_self_nonneg (gB2 P2 σ i ζ)]

lemma hasFDerivAt_inv_im (ζ : ℂ) (h : 0 < ζ.im) :
    HasFDerivAt (fun ζ : ℂ => ζ.im⁻¹) (pd 0 (-1 * (ζ.im⁻¹ * ζ.im⁻¹))) ζ := by
  have := (hasDerivAt_inv h.ne').comp_hasFDerivAt ζ (hasFDerivAt_im ζ)
  refine this.congr_fderiv ?_
  have : (-(ζ.im ^ 2)⁻¹) • pd 0 1 = pd (0:ℝ) (-1 * (ζ.im⁻¹ * ζ.im⁻¹)) := by
    rw [pd_smul]; apply pd_congr
    · simp
    · rw [mul_one, sq, mul_inv]; ring
  exact this

lemma hasFDerivAt_gA (i : ι) (ζ : ℂ) (h : 0 < ζ.im) :
    HasFDerivAt (gA P0 P2 σ i) (pd (-1 * (gB2 P2 σ i ζ * ζ.im⁻¹)) 0) ζ := by
  have h1 := HasFDerivAt.add_pd (hasFDerivAt_const_pd (P0 i) ζ)
    (HasFDerivAt.smul_pd (-P2 i) (hasFDerivAt_re ζ))
  have h2 := HasFDerivAt.smul_pd (σ i) h1
  refine h2.congr_fderiv (pd_congr ?_ ?_)
  · unfold gB2; field_simp; ring
  · ring

lemma hasFDerivAt_gB2 (i : ι) (ζ : ℂ) (h : 0 < ζ.im) :
    HasFDerivAt (gB2 P2 σ i) (pd 0 (gB2 P2 σ i ζ * ζ.im⁻¹)) ζ := by
  have h2 := HasFDerivAt.smul_pd (σ i) (HasFDerivAt.smul_pd (P2 i) (hasFDerivAt_im ζ))
  refine h2.congr_fderiv (pd_congr ?_ ?_)
  · ring
  · unfold gB2; field_simp

lemma hasFDerivAt_gB1 (i : ι) (ζ : ℂ) (h : 0 < ζ.im) :
    HasFDerivAt (gB1 P0 P1 P2 σ i)
      (pd (2 * (gA P0 P2 σ i ζ * ζ.im⁻¹)) (-1 * (gB1 P0 P1 P2 σ i ζ * ζ.im⁻¹))) ζ := by
  have hS := HasFDerivAt.add_pd
    (HasFDerivAt.add_pd (hasFDerivAt_const_pd (P1 i) ζ)
      (HasFDerivAt.smul_pd (2 * P0 i) (hasFDerivAt_re ζ)))
    (HasFDerivAt.smul_pd (-P2 i) (HasFDerivAt.mul_pd (hasFDerivAt_re ζ) (hasFDerivAt_re ζ)))
  have h2 := HasFDerivAt.smul_pd (σ i) (HasFDerivAt.mul_pd hS (hasFDerivAt_inv_im ζ h))
  refine h2.congr_fderiv (pd_congr ?_ ?_)
  · simp only [gA, gS]; field_simp; ring
  · simp only [gB1, gS]; field_simp; ring

/-- The upper half plane as a set of `ℂ`. -/
def upper : Set ℂ := {ζ | 0 < ζ.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

local notation "𝔛" => gX P0 P1 P2 σ

lemma hs_upper : ∀ ζ ∈ upper, 0 < ζ.im := fun _ h => h

lemma hX_upper : ∀ i, ∀ ζ ∈ upper, 0 ≤ (𝔛) i ζ := fun i ζ _ => gX_nonneg P0 P1 P2 σ i ζ

lemma pol_gY (r : ℕ) : Pol upper (𝔛) r 1 0 (gY : ι → ℂ → ℝ) := by
  induction r with
  | zero =>
    refine ⟨1, zero_le_one, fun i ζ hζ => (hasFDerivAt_inv_im ζ hζ).continuousAt.continuousWithinAt,
      fun i ζ hζ => ?_⟩
    have : 0 < ζ.im := hζ
    show |ζ.im⁻¹| ≤ 1 * ζ.im⁻¹ ^ 1 * (1 + (𝔛) i ζ) ^ 0
    rw [abs_of_pos (inv_pos.mpr this)]
    simp
  | succ r ih =>
    refine ⟨ih, fun _ _ => 0, fun _ ζ => -1 * (ζ.im⁻¹ * ζ.im⁻¹), fun i ζ hζ => ?_, Pol.zero _ _ _, ?_⟩
    · exact hasFDerivAt_inv_im ζ hζ
    · have h2 := Pol.mul (hs_upper) (hX_upper P0 P1 P2 σ) ih ih
      have h3 := Pol.smulFam (fun _ => (-1 : ℝ)) zero_le_one (by simp) (hs_upper)
        (hX_upper P0 P1 P2 σ) h2
      have h4 := Pol.monoN (hX_upper P0 P1 P2 σ) hs_upper h3 1
      exact h4.cast (by omega) (by omega)

lemma pol_step (c : ℝ) (r : ℕ) {F : ι → ℂ → ℝ} (hF : Pol upper (𝔛) r 0 1 F) :
    Pol upper (𝔛) r 1 2 (fun i ζ => c * (F i ζ * gY i ζ)) := by
  have h2 := Pol.mul (hs_upper) (hX_upper P0 P1 P2 σ) hF (pol_gY P0 P1 P2 σ r)
  have h3 := Pol.smulFam (fun _ => c) (abs_nonneg c) (fun _ => le_rfl) (hs_upper)
    (hX_upper P0 P1 P2 σ) h2
  have h4 := Pol.monoN (hX_upper P0 P1 P2 σ) hs_upper h3 1
  exact h4.cast (by omega) (by omega)

lemma abs_le_one_add_mul_self (a : ℝ) : |a| ≤ 1 + a * a := by
  nlinarith [sq_abs a, abs_nonneg a, sq_nonneg (|a| - 1)]

lemma pol_gens (r : ℕ) : Pol upper (𝔛) r 0 1 (gA P0 P2 σ) ∧ Pol upper (𝔛) r 0 1 (gB1 P0 P1 P2 σ) ∧
    Pol upper (𝔛) r 0 1 (gB2 P2 σ) := by
  induction r with
  | zero =>
    have e : ∀ i ζ, (𝔛) i ζ = gA P0 P2 σ i ζ * gA P0 P2 σ i ζ +
        (1 / 2) * (gB1 P0 P1 P2 σ i ζ * gB1 P0 P1 P2 σ i ζ) +
        (1 / 2) * (gB2 P2 σ i ζ * gB2 P2 σ i ζ) := fun _ _ => rfl
    refine ⟨⟨2, by norm_num, fun i ζ hζ => ?_, fun i ζ hζ => ?_⟩,
      ⟨2, by norm_num, fun i ζ hζ => ?_, fun i ζ hζ => ?_⟩,
      ⟨2, by norm_num, fun i ζ hζ => ?_, fun i ζ hζ => ?_⟩⟩
    · exact (hasFDerivAt_gA P0 P2 σ i ζ hζ).continuousAt.continuousWithinAt
    · have h1 := abs_le_one_add_mul_self (gA P0 P2 σ i ζ)
      have := e i ζ
      nlinarith [mul_self_nonneg (gB1 P0 P1 P2 σ i ζ), mul_self_nonneg (gB2 P2 σ i ζ)]
    · exact (hasFDerivAt_gB1 P0 P1 P2 σ i ζ hζ).continuousAt.continuousWithinAt
    · have h1 := abs_le_one_add_mul_self (gB1 P0 P1 P2 σ i ζ)
      have := e i ζ
      nlinarith [mul_self_nonneg (gA P0 P2 σ i ζ), mul_self_nonneg (gB2 P2 σ i ζ)]
    · exact (hasFDerivAt_gB2 P2 σ i ζ hζ).continuousAt.continuousWithinAt
    · have h1 := abs_le_one_add_mul_self (gB2 P2 σ i ζ)
      have := e i ζ
      nlinarith [mul_self_nonneg (gA P0 P2 σ i ζ), mul_self_nonneg (gB1 P0 P1 P2 σ i ζ)]
  | succ r ih =>
    obtain ⟨hA, hB1, hB2⟩ := ih
    refine ⟨⟨hA, fun i ζ => -1 * (gB2 P2 σ i ζ * gY i ζ), fun _ _ => 0,
        fun i ζ hζ => hasFDerivAt_gA P0 P2 σ i ζ hζ, pol_step P0 P1 P2 σ (-1) r hB2, Pol.zero _ _ _⟩,
      ⟨hB1, fun i ζ => 2 * (gA P0 P2 σ i ζ * gY i ζ), fun i ζ => -1 * (gB1 P0 P1 P2 σ i ζ * gY i ζ),
        fun i ζ hζ => hasFDerivAt_gB1 P0 P1 P2 σ i ζ hζ, pol_step P0 P1 P2 σ 2 r hA,
        pol_step P0 P1 P2 σ (-1) r hB1⟩,
      ⟨hB2, fun _ _ => 0, fun i ζ => 1 * (gB2 P2 σ i ζ * gY i ζ),
        fun i ζ hζ => ?_, Pol.zero _ _ _, pol_step P0 P1 P2 σ 1 r hB2⟩⟩
    exact (hasFDerivAt_gB2 P2 σ i ζ hζ).congr_fderiv (pd_congr rfl (by simp [gY]))

lemma pol_X (r : ℕ) : Pol upper (𝔛) r 0 2 (𝔛) := by
  obtain ⟨hA, hB1, hB2⟩ := pol_gens P0 P1 P2 σ r
  have a1 := Pol.mul (hs_upper) (hX_upper P0 P1 P2 σ) hA hA
  have a2 := Pol.mul (hs_upper) (hX_upper P0 P1 P2 σ) hB1 hB1
  have a3 := Pol.mul (hs_upper) (hX_upper P0 P1 P2 σ) hB2 hB2
  have b2 := Pol.smulFam (fun _ => (1 / 2 : ℝ)) (C := 1 / 2) (by norm_num) (fun _ => by norm_num) (hs_upper)
    (hX_upper P0 P1 P2 σ) a2
  have b3 := Pol.smulFam (fun _ => (1 / 2 : ℝ)) (C := 1 / 2) (by norm_num) (fun _ => by norm_num) (hs_upper)
    (hX_upper P0 P1 P2 σ) a3
  exact Pol.cast (by omega) (by omega) ((a1.add b2).add b3)

/-- The affine prefactor `c₀ + κ (c₁ B₁ + c₂ B₂)`. -/
def gQ (c0 c1 c2 : ℝ) (k : ι → ℝ) (i : ι) (ζ : ℂ) : ℝ :=
  c0 + k i * (c1 * gB1 P0 P1 P2 σ i ζ + c2 * gB2 P2 σ i ζ)

lemma pol_Q (c0 c1 c2 : ℝ) (k : ι → ℝ) (hk : ∀ i, |k i| ≤ 1) (r : ℕ) :
    Pol upper (𝔛) r 0 1 (gQ P0 P1 P2 σ c0 c1 c2 k) := by
  obtain ⟨hA, hB1, hB2⟩ := pol_gens P0 P1 P2 σ r
  have a0 := Pol.const (s := upper) (X := 𝔛) (fun _ => c0) (abs_nonneg c0) (fun _ => le_rfl) r
  have a0' : Pol upper (𝔛) r 0 1 (fun (_ : ι) (_ : ℂ) => c0) :=
    Pol.cast (by omega) (by omega) (Pol.monoN (hX_upper P0 P1 P2 σ) hs_upper a0 1)
  have a1 := Pol.smulFam (fun _ => c1) (abs_nonneg c1) (fun _ => le_rfl) (hs_upper)
    (hX_upper P0 P1 P2 σ) hB1
  have a2 := Pol.smulFam (fun _ => c2) (abs_nonneg c2) (fun _ => le_rfl) (hs_upper)
    (hX_upper P0 P1 P2 σ) hB2
  have a3 := Pol.smulFam k zero_le_one hk (hs_upper) (hX_upper P0 P1 P2 σ) (a1.add a2)
  exact a0'.add a3

end Gen

/-- Norm bounds for `ζ ↦ F ζ • w` from the partial derivatives of `F`. -/
lemma norm_derivs_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) {s : Set ℂ}
    (hso : IsOpen s) {F Fx Fy : ℂ → ℝ} {ζ : ℂ} (hζ : ζ ∈ s)
    (hd : ∀ ζ' ∈ s, HasFDerivAt F (pd (Fx ζ') (Fy ζ')) ζ') {a b c d : ℝ}
    (hdx : HasFDerivAt Fx (pd a b) ζ) (hdy : HasFDerivAt Fy (pd c d) ζ) :
    ‖fderiv ℝ (fun ζ => F ζ • w) ζ‖ ≤ (|Fx ζ| + |Fy ζ|) * ‖w‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun ζ => F ζ • w)) ζ‖ ≤ (|a| + |b| + (|c| + |d|)) * ‖w‖ := by
  have hG : ∀ ζ' ∈ s, HasFDerivAt (fun ζ => F ζ • w) ((pd (Fx ζ') (Fy ζ')).smulRight w) ζ' :=
    fun ζ' h => (hd ζ' h).smul_const w
  have hRn : ‖Complex.reCLM.smulRight w‖ ≤ ‖w‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Complex.reCLM_norm, one_mul]
  have hIn : ‖Complex.imCLM.smulRight w‖ ≤ ‖w‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Complex.imCLM_norm, one_mul]
  have hsm : ∀ (u v : ℝ), ‖(pd u v).smulRight w‖ ≤ (|u| + |v|) * ‖w‖ := fun u v => by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (norm_pd_le u v) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [(hG ζ hζ).fderiv]; exact hsm _ _
  · have e : ∀ ζ' ∈ s, fderiv ℝ (fun ζ => F ζ • w) ζ' =
        Fx ζ' • Complex.reCLM.smulRight w + Fy ζ' • Complex.imCLM.smulRight w := by
      intro ζ' h
      rw [(hG ζ' h).fderiv]
      ext v
      simp [pd_apply, add_smul, mul_smul]
    have hev : fderiv ℝ (fun ζ => F ζ • w) =ᶠ[nhds ζ] fun ζ' =>
        Fx ζ' • Complex.reCLM.smulRight w + Fy ζ' • Complex.imCLM.smulRight w :=
      Filter.eventuallyEq_of_mem (hso.mem_nhds hζ) e
    rw [hev.fderiv_eq]
    have h2 := (hdx.smul_const (Complex.reCLM.smulRight w)).add (hdy.smul_const (Complex.imCLM.smulRight w))
    have h2' : HasFDerivAt (fun ζ' => Fx ζ' • Complex.reCLM.smulRight w + Fy ζ' • Complex.imCLM.smulRight w)
        ((pd a b).smulRight (Complex.reCLM.smulRight w) + (pd c d).smulRight (Complex.imCLM.smulRight w)) ζ := h2
    rw [h2'.fderiv]
    refine (norm_add_le _ _).trans ?_
    have h3 := hsm a b
    have h4 : ‖(pd a b).smulRight (Complex.reCLM.smulRight w)‖ ≤ (|a| + |b|) * ‖w‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul (norm_pd_le a b) hRn (norm_nonneg _) (by positivity))
    have h5 : ‖(pd c d).smulRight (Complex.imCLM.smulRight w)‖ ≤ (|c| + |d|) * ‖w‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul (norm_pd_le c d) hIn (norm_nonneg _) (by positivity))
    nlinarith

lemma pow_exp_absorb (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ m * Real.exp (-t) ≤ C * Real.exp (-(t / 2)) := by
  refine ⟨2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2), by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((1 + t) / 2) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : (1 + t) ^ m ≤ 2 ^ m * m.factorial * Real.exp ((1 + t) / 2) := by
    rw [div_pow, div_le_iff₀ hf] at h
    have : (1 + t) ^ m = 2 ^ m * ((1 + t) ^ m / 2 ^ m) := by field_simp
    calc (1 + t) ^ m = 2 ^ m * ((1 + t) ^ m / 2 ^ m) := this
      _ ≤ 2 ^ m * (Real.exp ((1 + t) / 2) * m.factorial) := by
          gcongr
      _ = _ := by ring
  calc (1 + t) ^ m * Real.exp (-t) ≤ 2 ^ m * m.factorial * Real.exp ((1 + t) / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 ^ m * m.factorial * Real.exp (1 / 2) * Real.exp (-(t / 2)) := by
        rw [mul_assoc (2 ^ m * (m.factorial : ℝ)), ← Real.exp_add, mul_assoc _ (Real.exp (1 / 2)),
          ← Real.exp_add]
        congr 2 <;> ring

/-- The universal index set: a point `p ∈ ℝ³` and a scale `σ ≥ 1`. -/
abbrev Idx : Type := (Fin 3 → ℝ) × {σ : ℝ // 1 ≤ σ}

/-- `σ² · majorant z p` in the coordinates of `ζ`. -/
def profX (i : Idx) (ζ : ℂ) : ℝ :=
  gX (fun i : Idx => i.1 0) (fun i : Idx => i.1 1) (fun i : Idx => i.1 2) (fun i : Idx => i.2.1) i ζ

/-- The real profile `(c₀ + σ⁻¹ (c₁ B₁ + c₂ B₂)) e^{-X}`. -/
def profF (c0 c1 c2 : ℝ) (i : Idx) (ζ : ℂ) : ℝ :=
  gQ (fun i : Idx => i.1 0) (fun i : Idx => i.1 1) (fun i : Idx => i.1 2) (fun i : Idx => i.2.1)
    c0 c1 c2 (fun i : Idx => (i.2.1)⁻¹) i ζ * Real.exp (-profX i ζ)

lemma profX_nonneg (i : Idx) (ζ : ℂ) : 0 ≤ profX i ζ := gX_nonneg _ _ _ _ i ζ

/-- **Pointwise derivative bounds** for the profile (uniform in `p`, `σ ≥ 1`, and the unimodular phase). -/
theorem profile_bounds (c0 c1 c2 : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Idx) (ω : ℂ), ∀ ζ ∈ upper,
    ContDiffAt ℝ 2 (fun ζ => profF c0 c1 c2 i ζ • ω) ζ ∧
    ‖profF c0 c1 c2 i ζ • ω‖ ≤ K * ‖ω‖ * Real.exp (-(profX i ζ / 2)) ∧
    ‖fderiv ℝ (fun ζ => profF c0 c1 c2 i ζ • ω) ζ‖ ≤
      K * ‖ω‖ * ζ.im⁻¹ * Real.exp (-(profX i ζ / 2)) ∧
    ‖fderiv ℝ (fderiv ℝ (fun ζ => profF c0 c1 c2 i ζ • ω)) ζ‖ ≤
      K * ‖ω‖ * ζ.im⁻¹ ^ 2 * Real.exp (-(profX i ζ / 2)) := by
  let P0 : Idx → ℝ := fun i => i.1 0
  let P1 : Idx → ℝ := fun i => i.1 1
  let P2 : Idx → ℝ := fun i => i.1 2
  let σ : Idx → ℝ := fun i => i.2.1
  let k : Idx → ℝ := fun i => (i.2.1)⁻¹
  have hk : ∀ i, |k i| ≤ 1 := fun i => by
    have h1 : (1 : ℝ) ≤ i.2.1 := i.2.2
    simp only [k]
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ h1
  have hQ := fun r => pol_Q P0 P1 P2 σ c0 c1 c2 k hk r
  have hEx : Ex upper (gX P0 P1 P2 σ) 2 0 1
      (fun i ζ => gQ P0 P1 P2 σ c0 c1 c2 k i ζ * Real.exp (-gX P0 P1 P2 σ i ζ)) :=
    Pol.mul_exp hs_upper (hX_upper P0 P1 P2 σ) (pol_X P0 P1 P2 σ) (hQ 2)
  obtain ⟨⟨⟨K0, hK0, hb0⟩, -⟩, Fx, Fy, hd, ⟨⟨K1x, hK1x, hb1x⟩, Fxx, Fxy, hdx, ⟨K2xx, hK2xx, hb2xx⟩,
    ⟨K2xy, hK2xy, hb2xy⟩⟩, ⟨⟨K1y, hK1y, hb1y⟩, Fyx, Fyy, hdy, ⟨K2yx, hK2yx, hb2yx⟩,
    ⟨K2yy, hK2yy, hb2yy⟩⟩⟩ := hEx
  obtain ⟨C1, hC1, a1⟩ := pow_exp_absorb 1
  obtain ⟨C4, hC4, a4⟩ := pow_exp_absorb 4
  obtain ⟨C7, hC7, a7⟩ := pow_exp_absorb 7
  refine ⟨K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7, by positivity,
    fun i ω ζ hζ => ?_⟩
  have hy : 0 < ζ.im := hζ
  have hyi : 0 < ζ.im⁻¹ := inv_pos.mpr hy
  have ht : 0 ≤ profX i ζ := profX_nonneg i ζ
  have hnω : 0 ≤ ‖ω‖ := norm_nonneg _
  have hF : profF c0 c1 c2 i ζ = gQ P0 P1 P2 σ c0 c1 c2 k i ζ * Real.exp (-gX P0 P1 P2 σ i ζ) := rfl
  have hXe : profX i ζ = gX P0 P1 P2 σ i ζ := rfl
  have E := Real.exp_pos (-(profX i ζ / 2))
  -- generic absorption
  have abs_ : ∀ (K : ℝ) (j m : ℕ) (C : ℝ), 0 ≤ K → 0 ≤ C →
      (∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-t) ≤ C * Real.exp (-(t / 2))) →
      ∀ v : ℝ, |v| ≤ K * ζ.im⁻¹ ^ j * (1 + profX i ζ) ^ m * Real.exp (-profX i ζ) →
        |v| ≤ K * C * ζ.im⁻¹ ^ j * Real.exp (-(profX i ζ / 2)) := by
    intro K j m C hK hC ha v hv
    refine hv.trans ?_
    have := ha _ ht
    have hj : 0 ≤ K * ζ.im⁻¹ ^ j := by positivity
    calc K * ζ.im⁻¹ ^ j * (1 + profX i ζ) ^ m * Real.exp (-profX i ζ)
        = K * ζ.im⁻¹ ^ j * ((1 + profX i ζ) ^ m * Real.exp (-profX i ζ)) := by ring
      _ ≤ K * ζ.im⁻¹ ^ j * (C * Real.exp (-(profX i ζ / 2))) := mul_le_mul_of_nonneg_left this hj
      _ = _ := by ring
  have b0 := abs_ K0 0 1 C1 hK0 hC1 a1 (profF c0 c1 c2 i ζ) (by exact hb0 i ζ hζ)
  have b1x := abs_ K1x 1 4 C4 hK1x hC4 a4 (Fx i ζ) (by exact hb1x i ζ hζ)
  have b1y := abs_ K1y 1 4 C4 hK1y hC4 a4 (Fy i ζ) (by exact hb1y i ζ hζ)
  have b2xx := abs_ K2xx 2 7 C7 hK2xx hC7 a7 (Fxx i ζ) (by exact hb2xx i ζ hζ)
  have b2xy := abs_ K2xy 2 7 C7 hK2xy hC7 a7 (Fxy i ζ) (by exact hb2xy i ζ hζ)
  have b2yx := abs_ K2yx 2 7 C7 hK2yx hC7 a7 (Fyx i ζ) (by exact hb2yx i ζ hζ)
  have b2yy := abs_ K2yy 2 7 C7 hK2yy hC7 a7 (Fyy i ζ) (by exact hb2yy i ζ hζ)
  obtain ⟨n1, n2⟩ := norm_derivs_smul_le ω isOpen_upper hζ (F := fun ζ => profF c0 c1 c2 i ζ)
    (Fx := Fx i) (Fy := Fy i) (fun ζ' h => hd i ζ' h) (hdx i ζ hζ) (hdy i ζ hζ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- smoothness
    have h1 := (Pol.contDiffAt isOpen_upper (hQ 2) i ζ hζ)
    have h2 := (Pol.contDiffAt isOpen_upper (pol_X P0 P1 P2 σ 2) i ζ hζ)
    have h3 : ContDiffAt ℝ 2 (Real.exp ∘ fun ζ => -gX P0 P1 P2 σ i ζ) ζ :=
      (Real.contDiff_exp (n := 2)).contDiffAt.comp ζ h2.neg
    exact (h1.mul h3).smul contDiffAt_const
  · rw [norm_smul, Real.norm_eq_abs]
    have hKb : K0 * C1 ≤ K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7 := by
      nlinarith [mul_nonneg (add_nonneg hK1x hK1y) hC4,
        mul_nonneg (add_nonneg (add_nonneg (add_nonneg hK2xx hK2xy) hK2yx) hK2yy) hC7]
    have : |profF c0 c1 c2 i ζ| ≤ (K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7) *
        Real.exp (-(profX i ζ / 2)) := by
      refine b0.trans ?_
      simp only [pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right hKb E.le
    calc _ ≤ ((K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7) *
          Real.exp (-(profX i ζ / 2))) * ‖ω‖ := mul_le_mul_of_nonneg_right this hnω
      _ = _ := by ring
  · refine n1.trans ?_
    have hKb : (K1x + K1y) * C4 ≤ K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7 := by
      nlinarith [mul_nonneg hK0 hC1,
        mul_nonneg (add_nonneg (add_nonneg (add_nonneg hK2xx hK2xy) hK2yx) hK2yy) hC7]
    have s1 : |Fx i ζ| + |Fy i ζ| ≤ ((K1x + K1y) * C4) * (ζ.im⁻¹ * Real.exp (-(profX i ζ / 2))) := by
      simp only [pow_one] at b1x b1y
      nlinarith
    calc (|Fx i ζ| + |Fy i ζ|) * ‖ω‖ ≤ (((K1x + K1y) * C4) * (ζ.im⁻¹ * Real.exp (-(profX i ζ / 2)))) * ‖ω‖ :=
          mul_le_mul_of_nonneg_right s1 hnω
      _ ≤ ((K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7) *
            (ζ.im⁻¹ * Real.exp (-(profX i ζ / 2)))) * ‖ω‖ := by
          gcongr
      _ = _ := by ring
  · refine n2.trans ?_
    have hKb : (K2xx + K2xy + K2yx + K2yy) * C7 ≤
        K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7 := by
      nlinarith [mul_nonneg hK0 hC1, mul_nonneg (add_nonneg hK1x hK1y) hC4]
    have s1 : |Fxx i ζ| + |Fxy i ζ| + (|Fyx i ζ| + |Fyy i ζ|) ≤
        ((K2xx + K2xy + K2yx + K2yy) * C7) * (ζ.im⁻¹ ^ 2 * Real.exp (-(profX i ζ / 2))) := by
      nlinarith
    calc (|Fxx i ζ| + |Fxy i ζ| + (|Fyx i ζ| + |Fyy i ζ|)) * ‖ω‖ ≤
          (((K2xx + K2xy + K2yx + K2yy) * C7) * (ζ.im⁻¹ ^ 2 * Real.exp (-(profX i ζ / 2)))) * ‖ω‖ :=
          mul_le_mul_of_nonneg_right s1 hnω
      _ ≤ ((K0 * C1 + (K1x + K1y) * C4 + (K2xx + K2xy + K2yx + K2yy) * C7) *
            (ζ.im⁻¹ ^ 2 * Real.exp (-(profX i ζ / 2)))) * ‖ω‖ := by
          gcongr
      _ = _ := by ring

end DirichletWeylBound.POS.CuspSplit
