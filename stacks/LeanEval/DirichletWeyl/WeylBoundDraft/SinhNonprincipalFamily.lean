module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhBroadShellSelection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhNonprincipalFamily
open ProductMellin PhysicalProfileDyadic HOctantPoisson SinhBroadShellSelection

/-- The actual original resonance family of nonprincipal shell integrals, one spatial sign. -/
def signed {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ σ R ε : ℝ)(M K N : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortMinusResonance.middle q T K v,∑n∈Finset.range N,
      SinhHDyadicDual.term χ (AdmissibleShortHProfile.twist q true e) T Δ σ R ε M v e k n

/-- All original d, octant, broad physical packet and inward-radius sums cost only small
conductor powers. The exact harmonic d-weight and original radius cutoff are retained. -/
theorem exists_signed_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ)(hε : 0<ε)(hε1 : ε≤1)(M : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(T Δ σ R : ℝ)(K N : ℕ),
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → R₀≤R →
      ‖signed χ T Δ σ R ε M K N‖≤C*T*((q:ℝ)*T)^(23*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := SinhHDyadicDual.exists_bound hA hprime ε hε hε1
  obtain ⟨D,hD,hcount⟩ := SinhBroadPacketCount.exists_bound ε hε M
  obtain ⟨E,hE,houter⟩ := AdmissibleShortOuterMass.exists_weighted_bound ε hε
  refine ⟨8*C*D*E,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ σ R K N hT hσ hΔ hDT hR
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := by linarith only [hQ]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hcard (v : DyadicTailSummation.Index) : ((selected q T M K v).card:ℝ)≤D*Q^ε := by
    have hh : selected q T M K v⊆BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
      intro k hk
      exact (Finset.mem_filter.mp hk).2
    exact (by exact_mod_cast Finset.card_le_card hh : ((selected q T M K v).card:ℝ)≤
      ((BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K).card:ℝ)).trans
        (hcount q T K hQ)
  have hp : Q^(21*ε)*Q^ε*Q^ε=Q^(23*ε) := by
    rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    ring
  have hkbound (v : DyadicTailSummation.Index)(hv : v∈AdmissibleShortDyadicWindow.good Q)
      (e : Signs)(k : Index 4)(hk : k∈selected q T M K v) :
      ‖∑n∈Finset.range N,SinhHDyadicDual.term χ (AdmissibleShortHProfile.twist q true e)
        T Δ σ R ε M v e k n‖≤C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*Q^(21*ε) := by
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    have hlo : T/(64*Real.pi)≤AdmissibleShortHGaussianNormalized.center q v.2 (scales k) := by
      rw [center_eq]
      have hl : T/(32*Real.pi)≤AdmissibleShortPhysicalBranches.physicalX q v k := le_of_not_gt hm.2
      exact (div_le_div_of_nonneg_left hT0.le (by positivity : 0<32*Real.pi) (by nlinarith [Real.pi_pos] : 32*Real.pi≤64*Real.pi)).trans hl
    have hhi : AdmissibleShortHGaussianNormalized.center q v.2 (scales k)≤16*T := by
      rw [center_eq]
      have hh := le_of_not_gt hm.1
      linarith only [hh,hT0]
    exact hb q hq χ hχ (AdmissibleShortHProfile.twist q true e) T Δ σ R M N v e k
      hT hσ hΔ hDT hR hv hlo hhi
  unfold signed
  simp_rw [←sum_selected χ _ T Δ σ R ε M K N]
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,∑k∈selected q T M K v,
        ‖∑n∈Finset.range N,SinhHDyadicDual.term χ (AdmissibleShortHProfile.twist q true e) T Δ σ R ε M v e k n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑e : Signs,
        ((selected q T M K v).card:ℝ)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*Q^(21*ε)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈selected q T M K v,C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*Q^(21*ε) :=
          Finset.sum_le_sum (fun k hk=>hkbound v hv e k hk)
        _ = _ := by simp
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good Q,∑_e : Signs,
        (D*Q^ε)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*Q^(21*ε)) := by
      exact Finset.sum_le_sum (fun v _=>Finset.sum_le_sum (fun _ _=>
        mul_le_mul_of_nonneg_right (hcard v) (by positivity)))
    _ = (8*C*D*T)*(Q^(21*ε)*Q^ε)*(∑v∈AdmissibleShortDyadicWindow.good Q,‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D*T)*(Q^(21*ε)*Q^ε)*(E*Q^ε) := mul_le_mul_of_nonneg_left (houter q Q hQ) (by positivity)
    _ = (8*C*D*E)*T*(Q^(21*ε)*Q^ε*Q^ε) := by ring
    _ = _ := by rw [hp]

/-- Both original spatial signs of the full nonprincipal shell family. -/
def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R ε : ℝ)(M K N : ℕ) : ℂ :=
  signed χ T Δ 1 R ε M K N+signed χ T Δ (-1) R ε M K N

/-- The literal original full nonprincipal retained family satisfies the sharp T*Q^epsilon
bound; no artificial restriction on physical truncation K or inward depth N appears. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ)(hε : 0<ε)(M : ℕ) : ∃η C R₀ : ℝ,0<η ∧ η≤1 ∧ 0<C ∧ 4≤R₀ ∧
      ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ R : ℝ)(K N : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → R₀≤R →
      ‖value χ T Δ R η M K N‖≤C*T*((q:ℝ)*T)^ε := by
  let η : ℝ := min 1 (ε/23)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  have he : 23*η≤ε := by have h := min_le_right (1:ℝ) (ε/23);dsimp [η];linarith only [h]
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := exists_signed_bound hA hprime η hη hη1 M
  refine ⟨η,2*C,R₀,hη,hη1,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ R K N hT hΔ hDT hR
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hp := hb q hq χ hχ T Δ 1 R K N hT (by norm_num) hΔ hDT hR
  have hm := hb q hq χ hχ T Δ (-1) R K N hT (by norm_num) hΔ hDT hR
  apply ((norm_add_le _ _).trans (add_le_add hp hm)).trans
  calc
    _ = (2*C)*T*((q:ℝ)*T)^(23*η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ he) (by positivity)

end DirichletWeylBound.SinhNonprincipalFamily
