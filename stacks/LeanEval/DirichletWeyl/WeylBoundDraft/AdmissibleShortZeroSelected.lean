module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroBad
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroSelected
open HOctantPoisson

/-- Every width below one half satisfies the exact physical short-transform constraints. -/
lemma width {T ε0 : ℝ} (hT : 1≤T) (hε0 : 0<ε0) (he : ε0≤1/2) :
    1≤T^ε0 ∧ T^ε0≤T ∧ (T^ε0)^2≤T := by
  have hT0 : 0<T := by linarith
  refine ⟨Real.one_le_rpow hT hε0.le,?_,?_⟩
  · calc
      _ ≤ T^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one _
  · rw [←Real.rpow_mul_natCast hT0.le]
    calc
      _ ≤ T^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num;linarith)
      _ = T := Real.rpow_one _

/-- The literal selected zero family has the sharp short bound with a common positive width cap.
The constant is uniform in every width below that cap, all finite frequency sets and both signs;
the genuine Fourier estimate and the actual AFE tail have both been discharged. -/
theorem exists_bound (η : ℝ) (hη : 0<η) (M : ℕ) :
    ∃εmax C : ℝ,0<εmax ∧ εmax≤1/2 ∧ 0<C ∧ ∀ε0 : ℝ,0<ε0 → ε0≤εmax →
      ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(b : Bool) (T : ℝ),32≤T → ∀S : Finset Frequency,
      ‖AdmissibleShortZeroFamily.family χ b T (T^ε0) (AdmissibleShortZeroOutside.selected q T M) S‖≤
        C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨ε,εmax,J,hε,hemax,hehalf,hJ,hj⟩ := AdmissibleShortZeroLoss.exists_bound η hη
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroNarrow.exists_bound ε hε
  obtain ⟨B,hB,hb⟩ := AdmissibleShortZeroBad.exists_bound (2*ε) 1 (by positivity) (by norm_num) M
  refine ⟨εmax,A*J+B,hemax,hehalf,by positivity,?_⟩
  intro ε0 hε0 he q inst hq χ hχ b T hT S
  have hT1 : 1≤T := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 2≤(q:ℝ)*T := by nlinarith
  obtain ⟨hΔ,hDT,hD2T⟩ := width hT1 hε0 (he.trans hehalf)
  have hn := ha q hq χ hχ b T (T^ε0) M hT hΔ hDT hQ S
  have ht := hb q χ b T (T^ε0) hΔ hD2T hQ (AdmissibleShortZeroOutside.selected q T M) S
    (AdmissibleShortZeroOutside.selected_subset q T M)
  have hn' : ‖AdmissibleShortZeroNarrow.family χ b T (T^ε0) (2*ε)
      (AdmissibleShortZeroOutside.selected q T M) S‖≤A*J*(q:ℝ)^η*T^(1+η) := by
    apply hn.trans
    have h := mul_le_mul_of_nonneg_left (hj q (NeZero.pos q) T ε0 hT1 hε0 he) hA.le
    convert h using 1 <;> ring
  have hsmall : ((q:ℝ)*T)^(-(1:ℝ))≤(q:ℝ)^η*T^(1+η) := by
    calc
      _ ≤ ((q:ℝ)*T)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 := Real.rpow_zero _
      _ ≤ _ := by
        have h1 := Real.one_le_rpow hq1 hη.le
        have h2 := Real.one_le_rpow hT1 (show 0≤1+η by linarith)
        nlinarith
  rw [AdmissibleShortZeroNarrow.decomposition χ b T (T^ε0) (2*ε)]
  calc
    _ ≤ ‖AdmissibleShortZeroNarrow.family χ b T (T^ε0) (2*ε) (AdmissibleShortZeroOutside.selected q T M) S‖+
        ‖AdmissibleShortZeroNarrow.badPart χ b T (T^ε0) (2*ε) (AdmissibleShortZeroOutside.selected q T M) S‖ := norm_add_le _ _
    _ ≤ A*J*(q:ℝ)^η*T^(1+η)+B*((q:ℝ)^η*T^(1+η)) :=
      add_le_add hn' (ht.trans (mul_le_mul_of_nonneg_left hsmall hB.le))
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortZeroSelected
