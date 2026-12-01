module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHFullDyadicPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhBroadPacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhHPrincipalFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized

/-- Original good harmonic indices, octants, physical packets and inward principal shells. -/
def signed {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R σ ε : ℝ)(M N : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈S v,∑n∈Finset.range N,
    AdmissibleShortSinhPrincipalResidue.principal χ T Δ R (SinhDyadicMass.radius n) M v e k σ (1/2-ε)

/-- Both original cosine signs are retained in the actual principal family. -/
def family {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R ε : ℝ)(M N : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) : ℂ :=
  signed χ T Δ R 1 ε M N S+signed χ T Δ R (-1) ε M N S

/-- The genuine broad packet count and harmonic coefficient mass cost only two
additional epsilon powers; all original errors have already been included. -/
theorem exists_signed_bound (η ε : ℝ)(hη : 0<η)(hε : 0<ε)(hε2 : ε<1/2)(M : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ : ℝ,∀N K : ℕ,
    ∀S : DyadicTailSummation.Index→Finset (Index 4),
    64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),S v⊆BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) →
    (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀k∈S v,
      T/(64*Real.pi)≤center q v.2 (scales k) ∧ center q v.2 (scales k)≤16*T) →
    ‖signed χ T Δ (((q:ℝ)*T)^η) σ ε M N S‖≤C*T*((q:ℝ)*T)^(23*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := SinhHFullDyadicPrincipal.exists_bound η ε hη hε hε2
  obtain ⟨D,hD,hd⟩ := SinhBroadPacketCount.exists_bound ε hε M
  obtain ⟨J,hJ,hj⟩ := AdmissibleShortOuterMass.exists_weighted_bound ε hε
  refine ⟨8*C*D*J,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ σ N K S hT hσ hΔ hDT hR hS hX
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ0 : 0<(q:ℝ)*T := by linarith only [hQ]
  have hcard (v : DyadicTailSummation.Index)(hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T)) :
      ((S v).card:ℝ)≤D*((q:ℝ)*T)^ε := by
    exact (by exact_mod_cast Finset.card_le_card (hS v hv) : ((S v).card:ℝ)≤
      ((BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K).card:ℝ)).trans (hd q T K hQ)
  have hpoint (v : DyadicTailSummation.Index)(hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
      (e : Signs)(k : Index 4)(hk : k∈S v) :=
    hb q hq χ hχ T Δ σ M N v e k hT hσ hΔ hDT hR hv (hX v hv k hk).1 (hX v hv k hk).2
  unfold signed
  calc
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈S v,
        ‖∑n∈Finset.range N,AdmissibleShortSinhPrincipalResidue.principal χ T Δ (((q:ℝ)*T)^η)
          (SinhDyadicMass.radius n) M v e k σ (1/2-ε)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>(norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _=>norm_sum_le _ _))))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑_e : Signs,
        (D*((q:ℝ)*T)^ε)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε)) := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑_k∈S v,C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) :=
          Finset.sum_le_sum (hpoint v hv e)
        _ = ((S v).card:ℝ)*(C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard v hv) (by positivity)
    _ = (8*C*D*T*((q:ℝ)*T)^ε*((q:ℝ)*T)^(21*ε))*
        ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*C*D*T*((q:ℝ)*T)^ε*((q:ℝ)*T)^(21*ε))*(J*((q:ℝ)*T)^ε) :=
      mul_le_mul_of_nonneg_left (hj q ((q:ℝ)*T) hQ) (by positivity)
    _ = (8*C*D*J)*T*(((q:ℝ)*T)^ε*((q:ℝ)*T)^(21*ε)*((q:ℝ)*T)^ε) := by ring
    _ = _ := by
      rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
      congr 2
      ring

/-- Complete literal original principal family, both signs, at unchanged R=Q^eta. -/
theorem exists_bound (η ε : ℝ)(hη : 0<η)(hε : 0<ε)(hε2 : ε<1/2)(M : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ : ℝ,∀N K : ℕ,
    ∀S : DyadicTailSummation.Index→Finset (Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),S v⊆BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K) →
    (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀k∈S v,
      T/(64*Real.pi)≤center q v.2 (scales k) ∧ center q v.2 (scales k)≤16*T) →
    ‖family χ T Δ (((q:ℝ)*T)^η) ε M N S‖≤C*T*((q:ℝ)*T)^(23*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := exists_signed_bound η ε hη hε hε2 M
  refine ⟨2*C,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ N K S hT hΔ hDT hR hS hX
  unfold family
  exact ((norm_add_le _ _).trans (add_le_add
    (hb q hq χ hχ T Δ 1 N K S hT (by norm_num) hΔ hDT hR hS hX)
    (hb q hq χ hχ T Δ (-1) N K S hT (by norm_num) hΔ hDT hR hS hX))).trans_eq (by ring)

end DirichletWeylBound.SinhHPrincipalFamily
