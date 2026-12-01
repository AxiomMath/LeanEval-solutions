module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFinitePhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileCalculus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpectralModulusProfile
open CoupledPoissonWeight CoshSpectralSpatialCoefficients

abbrev Domain := Space × ℝ

def compactBox : Set Domain := tsupport DyadicRescale.profile ×ˢ Icc (1/2 : ℝ) 2

lemma compact_box : IsCompact compactBox := DyadicRescale.compact_profile.prod isCompact_Icc

def modulus (p : Domain) : ℝ := CoupledPoissonDomination.positiveClip (1/2) p.2

lemma modulus_pos (p : Domain) : 0<modulus p :=
  lt_of_lt_of_le (by norm_num) (CoupledPoissonDomination.positiveClip_lower (by norm_num) p.2)

lemma contDiff_modulus : ContDiff ℝ ∞ modulus :=
  (CoupledPoissonDomination.contDiff_positiveClip (1/2)).comp contDiff_snd

/-- Fixed smooth scalar retains the actual modulus window and each correction's modulus power. -/
def scalar (j : ℕ) (p : Domain) : ℂ :=
  (DyadicPartition.window p.2 : ℂ)*(Real.sqrt (modulus p) : ℂ)*(modulus p : ℂ)^j

lemma contDiff_scalar (j : ℕ) : ContDiff ℝ ∞ (scalar j) :=
  ((Complex.ofRealCLM.contDiff.comp (DyadicPartition.contDiff_window.comp contDiff_snd)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_modulus.sqrt (fun p => (modulus_pos p).ne')))).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_modulus).pow j)

def term {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) (p : Domain) : ℂ :=
  scalar j p*correction χ j T Y₁ Y₂ p.1

lemma contDiff_term {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (term χ j T Y₁ Y₂) :=
  (contDiff_scalar j).mul ((contDiff_correction χ j hT hY₁ hY₂).comp contDiff_fst)

lemma support_term {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) :
    Function.support (term χ j T Y₁ Y₂) ⊆ compactBox := by
  intro p hp
  have ha : correction χ j T Y₁ Y₂ p.1≠0 := right_ne_zero_of_mul hp
  have hw : DyadicPartition.window p.2≠0 := by
    intro hz
    exact hp (by simp [term,scalar,hz])
  exact ⟨subset_closure (support_correction χ j T Y₁ Y₂ ha),DyadicPartition.support_window hw⟩

/-- Genuine mixed modulus/spatial derivatives, before absorbing T^(2j) against X^j. -/
lemma exists_term_bound (j N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ n≤N, ∀ p : Domain, ‖iteratedFDeriv ℝ n (term χ j T Y₁ Y₂) p‖≤C*T^(2*j) := by
  obtain ⟨A,hA,hAb⟩ := CompactJetBounds.exists_jet_bound (contDiff_scalar j) compact_box N
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound (contDiff_fst : ContDiff ℝ ∞ (fun p : Domain => p.1)) compact_box N
  obtain ⟨B,hB,hBb⟩ := exists_correction_bound j N
  refine ⟨2^N*A*((N.factorial : ℝ)*B*D^N),by positivity,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂
  apply CompactJetBounds.jet_bound_global compact_box.isClosed (support_term χ j T Y₁ Y₂) (by positivity) N
  intro n hn p hp
  have hc := contDiff_correction χ j hT hY₁ hY₂
  have hcomp (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun p : Domain => correction χ j T Y₁ Y₂ p.1) p‖≤
        ((N.factorial : ℝ)*B*D^N)*T^(2*j) := by
    have h := norm_iteratedFDeriv_comp_le hc contDiff_fst (n := k) (by simp) p
      (C := B*T^(2*j)) (D := D) (fun i hi => hBb χ T Y₁ Y₂ hT hY₁ hY₂ i (hi.trans hk) _)
      (fun i hi hik => (hDb i (hik.trans hk) p hp).trans (by simpa using pow_le_pow_right₀ hD hi))
    apply h.trans
    calc
      _ = ((k.factorial : ℝ)*B*D^k)*T^(2*j) := by ring
      _ ≤ _ := by gcongr
  have h := FourierProfileCalculus.mul_jet_bound (contDiff_scalar j) (hc.comp contDiff_fst)
    (A := A) (B := ((N.factorial : ℝ)*B*D^N)*T^(2*j)) (S := 1) (by linarith) (by positivity) zero_le_one n p
    (fun i hi => by simpa using hAb i (hi.trans hn) p hp)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hcomp i (hi.trans hn))
  simp only [one_pow,mul_one] at h
  apply h.trans
  calc
    _ = (2^n*A*((N.factorial : ℝ)*B*D^N))*T^(2*j) := by ring
    _ ≤ _ := by gcongr;norm_num

/-- Joint compact modulus/spatial profile of the complete finite signed spectral amplitude. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) (p : Domain) : ℂ :=
  ∑j∈Finset.range R,CoshSpectralOperator.coefficient s X j*term χ j T Y₁ Y₂ p

lemma contDiff_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) :
    ContDiff ℝ ∞ (profile χ R T Y₁ Y₂ s X) :=
  ContDiff.sum (fun j _ => contDiff_const.mul (contDiff_term χ j hT hY₁ hY₂))

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) :
    Function.support (profile χ R T Y₁ Y₂ s X) ⊆ compactBox := by
  intro p hp
  by_contra hn
  exact hp (Finset.sum_eq_zero (fun j _ => by
    rw [show term χ j T Y₁ Y₂ p=0 from not_not.mp (fun hz => hn (support_term χ j T Y₁ Y₂ hz)),mul_zero]))

lemma compact_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) :
    HasCompactSupport (profile χ R T Y₁ Y₂ s X) :=
  HasCompactSupport.of_support_subset_isCompact compact_box (support_profile χ R T Y₁ Y₂ s X)

lemma coefficient_div (s X r : ℝ) (j : ℕ) :
    CoshSpectralOperator.coefficient s (X/r) j=CoshSpectralOperator.coefficient s X j*(r : ℂ)^j := by
  simp only [CoshSpectralOperator.coefficient,Complex.ofReal_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The true window is exactly the original finite profile with c replaced by c*r. -/
lemma profile_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ)
    (T Y₁ Y₂ s X : ℝ) (p : Domain) :
    profile χ R T Y₁ Y₂ s X p=(DyadicPartition.window p.2 : ℂ)*(Real.sqrt p.2 : ℂ)*
      CoshSpectralFiniteUnit.unit χ R T Y₁ Y₂ s (X/p.2) p.1 := by
  by_cases hw : DyadicPartition.window p.2=0
  · simp [profile,term,scalar,hw]
  have hm : modulus p=p.2 := CoupledPoissonDomination.positiveClip_eq (by norm_num) (DyadicPartition.support_window hw).1
  unfold profile CoshSpectralFiniteUnit.unit
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient_div,term,scalar,hm]
  ring

/-- All genuine joint modulus/spatial jets retain fixed height exponent as R grows. -/
theorem exists_profile_bound (R N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X →
      ∀ n≤N, ∀ p : Domain, ‖iteratedFDeriv ℝ n (profile χ R T Y₁ Y₂ s X) p‖≤C := by
  choose C hC hCb using (fun j => exists_term_bound j N)
  have hC0 : 0≤∑j∈Finset.range R,C j := Finset.sum_nonneg (fun j _ => (hC j).le)
  refine ⟨(∑j∈Finset.range R,C j)+1,by positivity,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX n hn p
  unfold profile
  rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
    (contDiff_const.mul (contDiff_term χ j hT hY₁ hY₂)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑j∈Finset.range R,C j := by
      apply Finset.sum_le_sum
      intro j _
      change ‖iteratedFDeriv ℝ n (fun p => CoshSpectralOperator.coefficient s X j • term χ j T Y₁ Y₂ p) p‖≤_
      rw [iteratedFDeriv_const_smul_apply' ((contDiff_term χ j hT hY₁ hY₂).of_le (by simp)).contDiffAt,norm_smul]
      calc
        _ ≤ ‖CoshSpectralOperator.coefficient s X j‖*(C j*T^(2*j)) :=
          mul_le_mul_of_nonneg_left (hCb j χ T Y₁ Y₂ hT hY₁ hY₂ n hn p) (norm_nonneg _)
        _ = C j*(‖CoshSpectralOperator.coefficient s X j‖*T^(2*j)) := by ring
        _ ≤ C j*1 := mul_le_mul_of_nonneg_left (CoshSpectralFiniteUnit.absorb hs hT hX j) (hC j).le
        _ = _ := mul_one _
    _ ≤ _ := by linarith

/-- Physical joint profile, before any stationary-coordinate transformation. -/
def physical (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (p : Domain) : ℂ :=
  CoshSpatialPhysical.prefactor T c s n*profile χ R T (DyadicRescale.firstScale q n)
    (DyadicRescale.secondScale q d n) s (NormalizedMinusEstimate.argumentScale n c) p

lemma prefactor_mul {c r : ℝ} (hc : 0<c) (_hr : 0<r) (T s : ℝ) (n : DyadicSeries.Scale) :
    CoshSpatialPhysical.prefactor T (c*r) s n=
      CoshSpatialPhysical.prefactor T c s n*(Real.sqrt r : ℂ) := by
  have he : NormalizedMinusEstimate.argumentScale n (c*r)=NormalizedMinusEstimate.argumentScale n c/r := by
    unfold NormalizedMinusEstimate.argumentScale
    ring
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  unfold CoshSpatialPhysical.prefactor
  rw [he,Real.sqrt_div hX.le]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Exact joint physical identity retains every point of the actual modulus partition window. -/
lemma physical_eq (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) (p : Domain) :
    physical R χ T d c s n p=(DyadicPartition.window p.2 : ℂ)*
      CoshSpectralFinitePhysical.signedAmplitude R χ T d (c*p.2) s n (DyadicRescale.scale n p.1) := by
  rw [physical,profile_eq,CoshSpectralFinitePhysical.signedAmplitude_scale]
  by_cases hw : DyadicPartition.window p.2=0
  · simp [hw]
  have hr : 0<p.2 := lt_of_lt_of_le (by norm_num) (DyadicPartition.support_window hw).1
  rw [prefactor_mul hc hr]
  have he : NormalizedMinusEstimate.argumentScale n (c*p.2)=NormalizedMinusEstimate.argumentScale n c/p.2 := by
    unfold NormalizedMinusEstimate.argumentScale
    ring
  rw [he]
  ring

lemma contDiff_physical (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 1≤T) (hd : 0<d) (c s : ℝ) (n : DyadicSeries.Scale) :
    ContDiff ℝ ∞ (physical R χ T d c s n) :=
  contDiff_const.mul (contDiff_profile χ R hT (CoshSpatialPhysical.firstScale_pos n)
    (CoshSpatialPhysical.secondScale_pos hd n) s _)

lemma compact_physical (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) : HasCompactSupport (physical R χ T d c s n) :=
  (compact_profile χ R T _ _ s _).mul_left

/-- Uniform normalized-modulus and spatial jets of the genuine physical amplitude. -/
theorem exists_physical_bound (R N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale),
      1≤T → 0<d → 0<c → |s|≤1 → T^2≤NormalizedMinusEstimate.argumentScale n c →
      ∀ j≤N, ∀ p : Domain, ‖iteratedFDeriv ℝ j (physical R χ T d c s n) p‖≤
        C*T^2/(TriplePhaseStationaryDyadic.heightScale n*Real.sqrt (NormalizedMinusEstimate.argumentScale n c)) := by
  obtain ⟨C,hC,hb⟩ := exists_profile_bound R N
  refine ⟨C/(2*Real.pi),by positivity,?_⟩
  intro q _ χ T d c s n hT hd hc hs hX j hj p
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  change ‖iteratedFDeriv ℝ j (fun p => CoshSpatialPhysical.prefactor T c s n • profile χ R T
    (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n) s (NormalizedMinusEstimate.argumentScale n c) p) p‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((contDiff_profile χ R hT hY₁ hY₂ s _).of_le (by simp)).contDiffAt,
    norm_smul,CoshSpatialPhysical.prefactor_norm hc]
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  have hX0 := CoshSpatialPhysical.argumentScale_pos hc n
  calc
    _ ≤ ((1/(2*Real.pi))*(T^2/(TriplePhaseStationaryDyadic.heightScale n*Real.sqrt (NormalizedMinusEstimate.argumentScale n c))))*C :=
      mul_le_mul_of_nonneg_left (hb χ T _ _ s _ hT hY₁ hY₂ hs hX j hj p) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CoshSpectralModulusProfile
