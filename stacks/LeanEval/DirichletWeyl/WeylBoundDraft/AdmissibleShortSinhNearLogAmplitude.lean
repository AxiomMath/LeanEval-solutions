module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLogAmplitude
open Complex Real Set ProductMellin
open scoped ContDiff

/-- The physical nearzero variable on all four logarithmic H coordinates and the fixed w interval. -/
def shape (p : Space 4 × ℝ) : ℝ := Real.exp (-p.1 3)*p.2

lemma smooth_shape : ContDiff ℝ ∞ shape := by unfold shape;fun_prop

/-- Literal original mixed AFE jet on the logarithmic nearzero chart. Both Gaussian
centers remain inside the unchanged corrected amplitude. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T Δ y₁ y₂ X R : ℝ) (p : Space 4 × ℝ) : ℂ :=
  AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ ((R/X)*shape p)

lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (X R : ℝ) :
    ContDiff ℝ ∞ (amplitude χ l m T Δ y₁ y₂ X R) :=
  (AdmissibleShortSinhNearAmplitude.smooth_jet χ l m hΔ hDT hy₁ hy₂).comp
    (contDiff_const.mul smooth_shape)

/-- The true T-normalized scalar amplitude has uniformly bounded full jets. -/
theorem exists_normalized_bound (N l m : ℕ) : ∃ A : ℝ,0<A ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ : ℝ),
      1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → ∀i≤N,∀u : ℝ,
      ‖iteratedFDeriv ℝ i (fun u=>AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ (T⁻¹*u)) u‖≤A := by
  choose c hc hb using fun i=>AdmissibleShortCoshAmplitude.exists_jet_bound i l m
  obtain ⟨A,hA,ha⟩ := GrowingPacketFiniteJets.exists_initial_segment_constant c N
  refine ⟨A,hA,?_⟩
  intro q χ T Δ y₁ y₂ hΔ hDT hy₁ hy₂ i hi u
  have hT : 0<T := by linarith
  have hs := AdmissibleShortSinhNearAmplitude.smooth_jet χ l m hΔ hDT hy₁ hy₂
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_const_smul (hs.of_le (by simp)) T⁻¹,norm_smul,Real.norm_eq_abs,
    abs_pow,abs_of_pos (inv_pos.mpr hT),
    AdmissibleShortCoshAmplitude.iteratedDeriv_jet_v χ i l m hΔ hDT hy₁ hy₂]
  calc
    _ ≤ (T⁻¹)^i*(c i*T^i*Real.exp (-|T⁻¹*u|/2)) :=
      mul_le_mul_of_nonneg_left (hb i χ T Δ y₁ y₂ _ hΔ hDT hy₁ hy₂) (by positivity)
    _ ≤ (T⁻¹)^i*(c i*T^i) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg (hc i).le (pow_nonneg hT.le i)) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (T⁻¹*u)]))) (by positivity)
    _ = c i := by rw [inv_pow];field_simp
    _ ≤ A := ha i hi

/-- All four log-coordinate derivatives, together with every fixed-support w derivative,
have the true nearzero scale (1+TR/X)^j. No derivative hypothesis is assumed. -/
theorem exists_bound {K : Set (Space 4)} (hK : IsCompact K) (N l m : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ X R : ℝ),
      1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<X → 0<R → ∀j≤N,∀p∈K×ˢIcc (-2:ℝ) 2,
      ‖iteratedFDeriv ℝ j (amplitude χ l m T Δ y₁ y₂ X R) p‖≤C*(1+T*R/X)^j := by
  obtain ⟨A,hA,ha⟩ := exists_normalized_bound N l m
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound smooth_shape (hK.prod isCompact_Icc) N
  refine ⟨(N.factorial:ℝ)*A*D^N,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR j hj p hp
  have hT : 0<T := by linarith
  let f := fun u : ℝ=>AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ (T⁻¹*u)
  let g := fun p : Space 4×ℝ=>(T*R/X)*shape p
  have hf : ContDiff ℝ ∞ f := (AdmissibleShortSinhNearAmplitude.smooth_jet χ l m hΔ hDT hy₁ hy₂).comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul smooth_shape
  have hfreq : 1≤D*(1+T*R/X) := by nlinarith [show 0≤T*R/X by positivity]
  have he : f ∘ g=amplitude χ l m T Δ y₁ y₂ X R := by
    funext p
    dsimp [f,g,amplitude]
    congr 1
    field_simp
  have hh := norm_iteratedFDeriv_comp_le hf hg (by simp : (j:ℕ∞ω)≤∞) p (C:=A) (D:=D*(1+T*R/X))
    (fun i hi=>ha χ T Δ y₁ y₂ hΔ hDT hy₁ hy₂ i (hi.trans hj) _) (by
      intro i hi hij
      change ‖iteratedFDeriv ℝ i (fun p=>(T*R/X) • shape p) p‖≤_
      rw [iteratedFDeriv_const_smul_apply' (smooth_shape.contDiffAt.of_le (by simp)),norm_smul,
        Real.norm_eq_abs,abs_of_pos (by positivity : 0<T*R/X)]
      calc
        _ ≤ (T*R/X)*D := mul_le_mul_of_nonneg_left (hd i (hij.trans hj) p hp) (by positivity)
        _ ≤ D*(1+T*R/X) := by nlinarith
        _ ≤ (D*(1+T*R/X))^i := by simpa only [pow_one] using pow_le_pow_right₀ hfreq hi)
  rw [he,mul_pow] at hh
  apply hh.trans
  have hjf : (j.factorial:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_le hj
  calc
    _ = (j.factorial:ℝ)*A*D^j*(1+T*R/X)^j := by ring
    _ ≤ _ := by gcongr

/-- The actual middle-band scale removes T/X from every full logarithmic/w jet. -/
theorem exists_middle_bound {K : Set (Space 4)} (hK : IsCompact K) (N l m : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ X R : ℝ),
      1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<X → 0<R → T/(64*Real.pi)≤X →
      ∀j≤N,∀p∈K×ˢIcc (-2:ℝ) 2,
      ‖iteratedFDeriv ℝ j (amplitude χ l m T Δ y₁ y₂ X R) p‖≤C*(1+R)^j := by
  obtain ⟨A,hA,ha⟩ := exists_bound hK N l m
  refine ⟨A*(64*Real.pi)^N,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR hTX j hj p hp
  apply (ha χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR j hj p hp).trans
  exact (mul_le_mul_of_nonneg_left (SinhNearScale.jet_scale_bound (by linarith : 0≤T) hX hR.le hTX hj) hA.le).trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearLogAmplitude
