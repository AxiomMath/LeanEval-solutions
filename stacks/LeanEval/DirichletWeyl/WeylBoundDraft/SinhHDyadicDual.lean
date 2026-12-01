module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhDyadicMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHNormalizedDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHDyadicDual
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHProfile

/-- A literal original physical shell nonprincipal integral at its genuine shifted contour. -/
def term {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(w : (ZMod q)ˣ)
    (T Δ σ R ε : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(n : ℕ) : ℂ :=
  AnisotropicProfileError.error χ w
    (verticalSpectrum (profile χ T Δ R (SinhDyadicMass.radius n) M v e k σ) (fun _=>1/2+ε)) (fun _=>1/2+ε)

/-- Uniform finite sum of the genuine normalized original shells, with no width loss. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ)(hε : 0<ε)(hε1 : ε≤1) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀T Δ σ R : ℝ,∀M N : ℕ,∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → R₀≤R →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
      ‖∑n∈Finset.range N,term χ w T Δ σ R ε M v e k n‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*T*((q:ℝ)*T)^(21*ε) := by
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := SinhHNormalizedDual.exists_bound hA hprime ε hε hε1 2
  refine ⟨4*C,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ w T Δ σ R M N v e k hT hσ hΔ hDT hR hv hXlo hXhi
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hpoint (n : ℕ) := (hb q hq χ hχ w T Δ σ (SinhDyadicMass.radius n) R M v e k hT hσ hΔ hDT
    (SinhDyadicMass.radius_pos n) (SinhDyadicMass.radius_le_half n) hR hv hXlo hXhi).2
  calc
    _ ≤ ∑n∈Finset.range N,‖term χ w T Δ σ R ε M v e k n‖ := norm_sum_le _ _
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

end DirichletWeylBound.SinhHDyadicDual
