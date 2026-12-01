module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalOriginalSaving
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHLeftDyadicPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhHFullDyadicPrincipal
open Complex Real Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhPrincipalTerms

/-- Complete actual inward-shell principal sum at the original radius Q^eta.
All residue strata, both carriers, contours and omitted spectra are included. -/
theorem exists_bound (η ε : ℝ)(hη : 0<η)(hε : 0<ε)(hε2 : ε<1/2) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ : ℝ,∀M N : ℕ,
    ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
    64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
    ‖∑n∈Finset.range N,AdmissibleShortSinhPrincipalResidue.principal χ T Δ (((q:ℝ)*T)^η)
      (SinhDyadicMass.radius n) M v e k σ (1/2-ε)‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) := by
  have hc : 0<(1/2:ℝ)-ε := by linarith only [hε2]
  have hc2 : (1/2:ℝ)-ε<1/2 := by linarith only [hε]
  obtain ⟨Kcut,Rd,hKcut,hRd,hdec⟩ := AdmissibleShortSinhPrincipalDecomposition.exists_decomposition
  obtain ⟨K,W,Re,hK,hW,hRe,herr⟩ := SinhPrincipalOriginalSaving.exists_bound Kcut hKcut (1/2-ε) ε hc hc2 hε
    (by linarith only [hε2])
  obtain ⟨Ce,hCe,herr⟩ := herr η 0 hη 2
  obtain ⟨Cl,Rl,hCl,hRl,hleft⟩ := SinhHLeftDyadicPrincipal.exists_pair_bound Kcut hKcut ε W hε hε2 hW
  refine ⟨Cl+8*Ce,max Rd (max Re Rl),by positivity,hRd.trans (le_max_left _ _),?_⟩
  intro q _ hq χ hχ T Δ σ M N v e k hT hσ hΔ hDT hR hv hXlo hXhi
  let R := ((q:ℝ)*T)^η
  let a := AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)
  let lterm := fun n : ℕ=>a*(left χ T Δ R (SinhDyadicMass.radius n) Kcut M v e k σ T (1/2-ε)
      (W*(T*SinhDyadicMass.radius n))+
    left χ T Δ R (SinhDyadicMass.radius n) Kcut M v e k σ (-T) (1/2-ε) (W*(T*SinhDyadicMass.radius n)))
  let cterm := fun (n : ℕ)(b : ℝ)=>contour χ T Δ R (SinhDyadicMass.radius n) Kcut M v e k σ b (1/2-ε)
    (T*SinhDyadicMass.radius n/(2*K)) (W*(T*SinhDyadicMass.radius n))
  let tterm := fun (n : ℕ)(b : ℝ)=>tail χ T Δ R (SinhDyadicMass.radius n) Kcut M v e k σ b (1/2-ε)
    (W*(T*SinhDyadicMass.radius n))
  let eterm := fun n : ℕ=>a*((cterm n T+cterm n (-T))+(tterm n T+tterm n (-T)))
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hRdR : Rd≤R := (le_max_left _ _).trans hR
  have hReR : Re≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRlR : Rl≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hW0 : 0<W := lt_of_lt_of_le zero_lt_one hW
  have hsplit (n : ℕ) :
      AdmissibleShortSinhPrincipalResidue.principal χ T Δ R (SinhDyadicMass.radius n) M v e k σ (1/2-ε)=
      lterm n+eterm n := by
    rw [hdec hq χ hχ T Δ σ (SinhDyadicMass.radius n) R M v e k hσ hΔ hDT
      (SinhDyadicMass.radius_pos n) (SinhDyadicMass.radius_le_half n) hRdR hXhi (1/2-ε)
      (T*SinhDyadicMass.radius n/(2*K)) (W*(T*SinhDyadicMass.radius n)) hc hc2
      (by positivity [SinhDyadicMass.radius_pos n]) (by positivity [SinhDyadicMass.radius_pos n])]
    dsimp only [lterm,eterm,cterm,tterm,a]
    ring
  have hl : ‖∑n∈Finset.range N,lterm n‖≤Cl*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) :=
    hleft q hq χ hχ T Δ σ R M N v e k hT hσ hΔ hDT hRlR hv hXlo hXhi
  have hepoint (n : ℕ) : ‖eterm n‖≤
      (2*Ce)*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*SinhDyadicMass.radius n/(1+Δ*SinhDyadicMass.radius n/2)^2 := by
    have hp := herr q hq χ hχ T Δ σ T (SinhDyadicMass.radius n) M v e k hT hσ hΔ hDT
      (abs_of_pos hT0) (SinhDyadicMass.radius_pos n) (SinhDyadicMass.radius_le_half n) hReR hv hXlo hXhi
    have hm := herr q hq χ hχ T Δ σ (-T) (SinhDyadicMass.radius n) M v e k hT hσ hΔ hDT
      (by rw [abs_neg,abs_of_pos hT0]) (SinhDyadicMass.radius_pos n) (SinhDyadicMass.radius_le_half n) hReR hv hXlo hXhi
    simp only [neg_zero,Real.rpow_zero,mul_one] at hp hm
    change ‖a*cterm n T‖+‖a*tterm n T‖≤_ at hp
    change ‖a*cterm n (-T)‖+‖a*tterm n (-T)‖≤_ at hm
    have heq : eterm n=(a*cterm n T+a*tterm n T)+(a*cterm n (-T)+a*tterm n (-T)) := by dsimp only [eterm];ring
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      ((add_le_add hp hm).trans_eq (by ring))
  have he : ‖∑n∈Finset.range N,eterm n‖≤8*Ce*‖AdmissibleShortHFullFamily.coefficient q v‖*T := by
    calc
      _ ≤ ∑n∈Finset.range N,‖eterm n‖ := norm_sum_le _ _
      _ ≤ ∑n∈Finset.range N,(2*Ce)*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*SinhDyadicMass.radius n/
          (1+Δ*SinhDyadicMass.radius n/2)^2 := Finset.sum_le_sum (fun n _=>hepoint n)
      _ = (2*Ce*‖AdmissibleShortHFullFamily.coefficient q v‖*T)*
          ∑n∈Finset.range N,Δ*SinhDyadicMass.radius n/(1+Δ*SinhDyadicMass.radius n/2)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ (2*Ce*‖AdmissibleShortHFullFamily.coefficient q v‖*T)*4 :=
        mul_le_mul_of_nonneg_left (SinhDyadicMass.sum (by linarith only [hΔ]) N) (by positivity)
      _ = _ := by ring
  change ‖∑n∈Finset.range N,AdmissibleShortSinhPrincipalResidue.principal χ T Δ R (SinhDyadicMass.radius n) M v e k σ (1/2-ε)‖≤_
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  apply (norm_add_le _ _).trans
  apply (add_le_add hl he).trans
  have hp : 1≤((q:ℝ)*T)^(21*ε) := Real.one_le_rpow hQ (by positivity)
  have he' : 8*Ce*‖AdmissibleShortHFullFamily.coefficient q v‖*T≤
      (8*Ce*‖AdmissibleShortHFullFamily.coefficient q v‖*T)*((q:ℝ)*T)^(21*ε) :=
    le_mul_of_one_le_right (by positivity) hp
  linarith [he']

end DirichletWeylBound.SinhHFullDyadicPrincipal
