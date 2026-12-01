module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhCompactification
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhNearLogPhase
open Complex Real Set ProductMellin
open scoped ContDiff

abbrev Chart := Space 4 × ℝ
abbrev Parameters := ℝ × (Fin 5→ℝ)

/-- Exact combined cubic compensation and two possible sinh spatial waves on the
nearzero chart. The five coefficients include the fixed spatial integration point. -/
def geometry (p : Chart × Parameters) : ℝ :=
  2*Real.pi*(p.2.2 4*Real.exp (-p.1.1 0-p.1.1 1-p.1.1 2+p.1.1 3)+
    2*p.2.2 3*Real.exp (p.1.1 3)*SinhCompactification.scaled (p.2.1,Real.exp (-p.1.1 3)*p.1.2)-
    ∑i : Fin 3,p.2.2 i.castSucc.castSucc*Real.exp (-p.1.1 i.castSucc+p.1.1 3))

lemma smooth_geometry : ContDiff ℝ ∞ geometry := by
  have hs : ContDiff ℝ ∞ (fun p : Chart×Parameters=>SinhCompactification.scaled
      (p.2.1,Real.exp (-p.1.1 3)*p.1.2)) := SinhCompactification.contDiff_scaled.comp (by fun_prop)
  unfold geometry
  fun_prop

def wave (P r : ℝ) (a : Fin 5→ℝ) (p : Chart) : ℂ :=
  Complex.exp (I*((P*geometry (p,(r,a)):ℝ):ℂ))

lemma smooth_wave (P r : ℝ) (a : Fin 5→ℝ) : ContDiff ℝ ∞ (wave P r a) := by
  unfold wave
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (smooth_geometry.comp (contDiff_id.prodMk contDiff_const))))).cexp

/-- Uniform genuine full log/w jets of the nonlinear sinh wave, through r=0.
All large coefficients cost a single polynomial scale P; no linearized phase is used. -/
theorem exists_bound {K : Set (Space 4)} (hK : IsCompact K) (B : ℝ) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀P r : ℝ,0≤P → r∈Icc 0 B → ∀a∈Icc (fun _ : Fin 5=>-1) (fun _=>1),
      ∀n≤N,∀p∈K×ˢIcc (-2:ℝ) 2,
      ‖iteratedFDeriv ℝ n (wave P r a) p‖≤C*(1+P)^n := by
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound smooth_geometry
    ((hK.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)) N
  refine ⟨(N.factorial:ℝ)*D^N,by positivity,?_⟩
  intro P r hP hr a ha n hn p hp
  have hg : ContDiff ℝ ∞ (fun p : Chart=>geometry (p,(r,a))) :=
    smooth_geometry.comp (contDiff_id.prodMk contDiff_const)
  have hfreq : 1≤D*(1+P) := by nlinarith
  have hh := FourierProfileCalculus.exp_jet_bound (contDiff_const.mul hg) n p (D:=D*(1+P)) (by
    intro i hi hin
    change ‖iteratedFDeriv ℝ i (fun p=>P • geometry (p,(r,a))) p‖≤_
    rw [iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hP]
    calc
      _ ≤ P*D := mul_le_mul_of_nonneg_left
        ((PartialJetNorm.norm_slice_le smooth_geometry i p (r,a)).trans
          (hd i (hin.trans hn) (p,(r,a)) ⟨hp,hr,ha⟩)) hP
      _ ≤ D*(1+P) := by nlinarith
      _ ≤ (D*(1+P))^i := by simpa only [pow_one] using pow_le_pow_right₀ hfreq hi)
  change ‖iteratedFDeriv ℝ n (wave P r a) p‖≤_ at hh
  apply hh.trans
  rw [mul_pow,mul_assoc]
  have hnf : (n.factorial:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_le hn
  gcongr

/-- The exact nonlinear sinh expression agrees with its nonsingular compact chart. -/
lemma sinh_identity {X R : ℝ} (hX : X≠0) (hR : R≠0) (p : Chart) :
    X*Real.exp (p.1 3)*Real.sinh ((R/(X*Real.exp (p.1 3)))*p.2)=
      R*Real.exp (p.1 3)*SinhCompactification.scaled (R/X,Real.exp (-p.1 3)*p.2) := by
  rw [SinhCompactification.scaled_eq (div_ne_zero hR hX),Real.exp_neg]
  have he : R/(X*Real.exp (p.1 3))*p.2=(R/X)*(Real.exp (p.1 3))⁻¹*p.2 := by ring
  rw [he]
  field_simp
end DirichletWeylBound.SinhNearLogPhase
