module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhDyadicMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHNormalizedLeftPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHLeftDyadicPrincipal
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhPrincipalTerms

/-- One genuine carrier of the original normalized finite-left principal. -/
def term {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (T Δ σ R K ε B b : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(n : ℕ) : ℂ :=
  AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)*
    left χ T Δ R (SinhDyadicMass.radius n) K M v e k σ b (1/2-ε) (B*(T*SinhDyadicMass.radius n))

/-- Uniform finite sum of the actual one-carrier original left principal shells. -/
theorem exists_bound (K : ℝ)(hK : 1≤K)(ε B : ℝ)(hε : 0<ε)(hε2 : ε<1/2)(hB : 1≤B) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ R b : ℝ,∀M N : ℕ,
      ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → R₀≤R →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
      ‖∑n∈Finset.range N,term χ T Δ σ R K ε B b M v e k n‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := SinhHNormalizedLeftPrincipal.exists_bound K hK ε B hε hε2 hB 2
  refine ⟨4*C,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ σ R b M N v e k hT hσ hΔ hDT hbt hR hv hXlo hXhi
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hpoint (n : ℕ) := hb q hq χ hχ T Δ σ b (SinhDyadicMass.radius n) R M v e k hT hσ hΔ hDT hbt
    (SinhDyadicMass.radius_pos n) (SinhDyadicMass.radius_le_half n) hR hv hXlo hXhi
  calc
    _ ≤ ∑n∈Finset.range N,‖term χ T Δ σ R K ε B b M v e k n‖ := norm_sum_le _ _
    _ ≤ ∑n∈Finset.range N,C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*SinhDyadicMass.radius n/
        (1+Δ*SinhDyadicMass.radius n/2)^2*((q:ℝ)*T)^(21*ε) := Finset.sum_le_sum (fun n _=>hpoint n)
    _ = (C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε))*
        ∑n∈Finset.range N,Δ*SinhDyadicMass.radius n/(1+Δ*SinhDyadicMass.radius n/2)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ (C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε))*4 :=
      mul_le_mul_of_nonneg_left (SinhDyadicMass.sum (by linarith only [hΔ]) N) (by positivity)
    _ = _ := by ring

/-- Both actual Gaussian carriers have the same uniform original-radius shell bound. -/
theorem exists_pair_bound (K : ℝ)(hK : 1≤K)(ε B : ℝ)(hε : 0<ε)(hε2 : ε<1/2)(hB : 1≤B) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ R : ℝ,∀M N : ℕ,
      ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → R₀≤R →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
      ‖∑n∈Finset.range N,AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)*
        (left χ T Δ R (SinhDyadicMass.radius n) K M v e k σ T (1/2-ε) (B*(T*SinhDyadicMass.radius n))+
         left χ T Δ R (SinhDyadicMass.radius n) K M v e k σ (-T) (1/2-ε) (B*(T*SinhDyadicMass.radius n)))‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := exists_bound K hK ε B hε hε2 hB
  refine ⟨2*C,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ σ R M N v e k hT hσ hΔ hDT hR hv hXlo hXhi
  have hT0 : 0≤T := le_trans (by positivity) hT
  have hp := hb q hq χ hχ T Δ σ R T M N v e k hT hσ hΔ hDT (abs_of_nonneg hT0) hR hv hXlo hXhi
  have hm := hb q hq χ hχ T Δ σ R (-T) M N v e k hT hσ hΔ hDT (by rw [abs_neg,abs_of_nonneg hT0]) hR hv hXlo hXhi
  simp only [mul_add,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

end DirichletWeylBound.SinhHLeftDyadicPrincipal
