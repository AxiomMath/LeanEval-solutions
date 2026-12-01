module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ParametricCarrierIBP
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactIntegralJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ParametricCarrierIntegral
open Complex Real Set MeasureTheory
open scoped ContDiff
variable {P : Type*}[NormedAddCommGroup P][NormedSpace ℝ P]

/-- The exact joint oscillatory integrand after physical integration by parts. -/
def integrand (n : ℕ)(R : ℝ)(φ : P×ℝ→ℝ)(w a : P×ℝ→ℂ)(p : P×ℝ) : ℂ :=
  Complex.exp (I*(R:ℂ)*(φ p:ℂ))*ParametricCarrierIBP.jet n w a p

lemma smooth (n : ℕ)(R : ℝ){φ : P×ℝ→ℝ}{w a : P×ℝ→ℂ}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (integrand n R φ w a) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp).mul (ParametricCarrierIBP.smooth n hw ha)

lemma support (n : ℕ)(R : ℝ)(φ : P×ℝ→ℝ)(w a : P×ℝ→ℂ) :
    tsupport (integrand n R φ w a)⊆tsupport a :=
  tsupport_mul_subset_right.trans (ParametricCarrierIBP.tsupport_subset n w a)

/-- Exact parameterwise identity with constant normalization, before logarithmic differentiation. -/
lemma identity (n : ℕ)(R Λ : ℝ){φ : P×ℝ→ℝ}{w a : P×ℝ→ℂ}{u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)
    (hs : ∀p,Function.support (fun u=>a (p,u))⊆Icc u₀ u₁)
    (hd : ∀p,∀u∈tsupport (fun u=>a (p,u)),w (p,u)*((deriv (fun v=>φ (p,v)) u:ℝ):ℂ)=(Λ:ℂ)) (p : P) :
    (-I*((R*Λ:ℝ):ℂ))^n*(∫u : ℝ,integrand 0 R φ w a (p,u))=
      ∫u : ℝ,integrand n R φ w a (p,u) := by
  have h := ParametricCarrierIBP.identity n R Λ
    (hφ.comp (contDiff_const.prodMk contDiff_id))
    (hw.comp (contDiff_const.prodMk contDiff_id))
    (ha.comp (contDiff_const.prodMk contDiff_id)) (hs p) (hd p)
  simp only [Function.comp_def,id_eq] at h
  have hj := ParametricCarrierIBP.slice n hw ha p
  simpa only [CompactPartialIBP.J,CompactPartialIBP.osc,integrand,
    ←hj,ParametricCarrierIBP.jet,CompactPartialIBP.jet,mul_assoc] using h

/-- Parameter differentiation preserves every power of the constant physical IBP normalization. -/
theorem norm_jet_eq (n k : ℕ)(R Λ : ℝ){φ : P×ℝ→ℝ}{w a : P×ℝ→ℂ}{K : Set P}{u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)(hK : IsCompact K)
    (hs : tsupport a⊆K×ˢIcc u₀ u₁)
    (hd : ∀p,∀u∈tsupport (fun u=>a (p,u)),w (p,u)*((deriv (fun v=>φ (p,v)) u:ℝ):ℂ)=(Λ:ℂ)) (p : P) :
    |R*Λ|^n*‖iteratedFDeriv ℝ k (fun z=>∫u : ℝ,integrand 0 R φ w a (z,u)) p‖=
      ‖∫u : ℝ,iteratedFDeriv ℝ k (fun z=>integrand n R φ w a (z,u)) p‖ := by
  have hz (j : ℕ)(v : P×ℝ)(hv : v∉K×ˢIcc u₀ u₁) : integrand j R φ w a v=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hv (hs (support j R φ w a h)))
  have hi := JointSmoothIntegral.hasFTaylorSeries_integral_compact (volume : Measure ℝ)
    (smooth 0 R hφ hw ha) hK isCompact_Icc (hz 0)
  have he : (fun z=>(-I*((R*Λ:ℝ):ℂ))^n*(∫u : ℝ,integrand 0 R φ w a (z,u)))=
      (fun z=>∫u : ℝ,integrand n R φ w a (z,u)) := by
    funext z
    exact identity n R Λ hφ hw ha (fun z u hu=> (hs (subset_closure hu)).2) hd z
  have hh := congrArg (fun f : P→ℂ=>iteratedFDeriv ℝ k f p) he
  rw [show (fun z=>(-I*((R*Λ:ℝ):ℂ))^n*(∫u : ℝ,integrand 0 R φ w a (z,u)))=
    (fun z=>(-I*((R*Λ:ℝ):ℂ))^n • (∫u : ℝ,integrand 0 R φ w a (z,u))) from rfl,
    iteratedFDeriv_const_smul_apply' (hi.contDiff.contDiffAt.of_le (by simp)),
    CompactIntegralJet.jet_eq volume (smooth n R hφ hw ha) hK isCompact_Icc (hz n)] at hh
  have hn := congrArg norm hh
  simpa only [norm_smul,norm_pow,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul] using hn

/-- A finite explicit constant for the parameter derivatives of the integrated-by-parts amplitude. -/
def jetConstant (n k : ℕ)(D : ℝ) : ℝ :=
  ∑i∈Finset.range (k+1),(k.choose i:ℝ)*CompactPartialIBP.jetConstant n (k-i) D

lemma jetConstant_nonneg (n k : ℕ){D : ℝ}(hD : 0≤D) : 0≤jetConstant n k D :=
  Finset.sum_nonneg (fun _i _=>mul_nonneg (Nat.cast_nonneg _) (CompactPartialIBP.jetConstant_nonneg _ _ hD))

/-- Only parameter derivatives of the oscillation are used after the physical IBP step. -/
lemma norm_partial_le (n k : ℕ)(R : ℝ){φ : P×ℝ→ℝ}{w a : P×ℝ→ℂ}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)
    {D B E : ℝ}(hD : 0≤D)(hB : 0≤B)(hE : 0≤E)(p : P)(u : ℝ)
    (hwB : ∀j≤n+k,‖iteratedFDeriv ℝ j w (p,u)‖≤D)
    (haB : ∀j≤n+k,‖iteratedFDeriv ℝ j a (p,u)‖≤B)
    (hphase : ∀j≤k,‖iteratedFDeriv ℝ j (fun z=>Complex.exp (I*(R:ℂ)*(φ (z,u):ℂ))) p‖≤E) :
    ‖iteratedFDeriv ℝ k (fun z=>integrand n R φ w a (z,u)) p‖≤jetConstant n k D*E*B := by
  have he : ContDiff ℝ ∞ (fun z=>Complex.exp (I*(R:ℂ)*(φ (z,u):ℂ))) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp).comp (contDiff_id.prodMk contDiff_const)
  have hj := (ParametricCarrierIBP.smooth n hw ha).comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : P=>u)))
  apply (norm_iteratedFDeriv_mul_le he hj p (n:=k) (by simp)).trans
  rw [jetConstant,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i≤k := by have := Finset.mem_range.mp hi;omega
  have hb := (PartialJetNorm.norm_slice_le (ParametricCarrierIBP.smooth n hw ha) (k-i) p u).trans
    (ParametricCarrierIBP.norm_jet n (k-i) hw ha hD hB (p,u)
      (fun j hj=>hwB j (by omega)) (fun j hj=>haB j (by omega)))
  calc
    _ ≤ (k.choose i:ℝ)*E*(CompactPartialIBP.jetConstant n (k-i) D*B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hphase i hik) (by positivity)) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The actual compact integral jet keeps the n-th power of the fixed physical normalization. -/
theorem norm_jet_le (n k : ℕ)(R Λ : ℝ){φ : P×ℝ→ℝ}{w a : P×ℝ→ℂ}{K : Set P}
    (hφ : ContDiff ℝ ∞ φ)(hw : ContDiff ℝ ∞ w)(ha : ContDiff ℝ ∞ a)(hK : IsCompact K)
    (hs : tsupport a⊆K×ˢIcc (-2:ℝ) 2)
    (hd : ∀p,∀u∈tsupport (fun u=>a (p,u)),w (p,u)*((deriv (fun v=>φ (p,v)) u:ℝ):ℂ)=(Λ:ℂ))
    (hR : R*Λ≠0){D B E : ℝ}(hD : 0≤D)(hB : 0≤B)(hE : 0≤E)(p : P)
    (hwB : ∀u∈Icc (-2:ℝ) 2,∀j≤n+k,‖iteratedFDeriv ℝ j w (p,u)‖≤D)
    (haB : ∀u∈Icc (-2:ℝ) 2,∀j≤n+k,‖iteratedFDeriv ℝ j a (p,u)‖≤B)
    (hphase : ∀u∈Icc (-2:ℝ) 2,∀j≤k,‖iteratedFDeriv ℝ j (fun z=>Complex.exp (I*(R:ℂ)*(φ (z,u):ℂ))) p‖≤E) :
    ‖iteratedFDeriv ℝ k (fun z=>∫u : ℝ,integrand 0 R φ w a (z,u)) p‖≤
      4*jetConstant n k D*E*B/|R*Λ|^n := by
  have hz (z : P)(u : ℝ)(hu : u∉Icc (-2:ℝ) 2) : integrand n R φ w a (z,u)=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hu (hs (support n R φ w a h)).2)
  let C := jetConstant n k D*E*B
  have hi : Integrable ((Icc (-2:ℝ) 2).indicator (fun _ : ℝ=>C)) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hb (u : ℝ) : ‖iteratedFDeriv ℝ k (fun z=>integrand n R φ w a (z,u)) p‖≤
      (Icc (-2:ℝ) 2).indicator (fun _ : ℝ=>C) u := by
    by_cases hu : u∈Icc (-2:ℝ) 2
    · rw [indicator_of_mem hu]
      exact norm_partial_le n k R hφ hw ha hD hB hE p u (hwB u hu) (haB u hu) (hphase u hu)
    · have he : (fun z=>integrand n R φ w a (z,u))=0 := funext (fun z=>hz z u hu)
      simp only [indicator_of_notMem hu,he,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,le_refl]
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hR) n)).mpr
  rw [mul_comm,norm_jet_eq n k R Λ hφ hw ha hK hs hd]
  apply (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)).trans_eq
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real_def,Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2-(-2)),smul_eq_mul]
  dsimp [C]
  ring

end DirichletWeylBound.ParametricCarrierIntegral
