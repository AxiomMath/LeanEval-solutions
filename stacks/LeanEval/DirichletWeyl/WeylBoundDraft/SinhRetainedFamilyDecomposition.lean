module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNonprincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedSeriesSplit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhRetainedFamilyDecomposition
open ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- The actual original principal shell family on a genuine right contour. -/
def principal {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M K N : ℕ)(ρ : Fin 4→ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortMinusResonance.middle q T K v,∑n∈Finset.range N,
      (AnisotropicPrincipalProfile.error χ
        (verticalSpectrum (AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k 1) ρ) ρ+
       AnisotropicPrincipalProfile.error χ
        (verticalSpectrum (AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k (-1)) ρ) ρ)

/-- The actual finite original shell family has precisely its principal and nonprincipal
parts on their independent valid contours. -/
theorem shell_family_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ R η : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(hη : 0<η)(M K N : ℕ)
    (ρ : Fin 4→ℝ)(hρ : ∀i,1<ρ i) :
    SinhRetainedFamilyAssembly.family χ T Δ R M N (AdmissibleShortMinusResonance.middle q T K)=
      principal χ T Δ R M K N ρ+SinhNonprincipalFamily.value χ T Δ R η M K N := by
  unfold SinhRetainedFamilyAssembly.family principal SinhNonprincipalFamily.value SinhNonprincipalFamily.signed
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  rw [SinhRetainedSeriesSplit.series_eq hq χ hχ hΔ hDT (by norm_num : (1:ℝ)^2=1)
    (SinhDyadicMass.radius_pos n) hR M v e k ρ (fun _=>1/2+η) hρ (fun _=>by linarith only [hη]),
    SinhRetainedSeriesSplit.series_eq hq χ hχ hΔ hDT (by norm_num : (-1:ℝ)^2=1)
    (SinhDyadicMass.radius_pos n) hR M v e k ρ (fun _=>1/2+η) hρ (fun _=>by linarith only [hη])]
  unfold SinhHDyadicDual.term
  ring

/-- Literal original broad retained family equals its outer-v term and full principal and
nonprincipal shell families. No radius replacement or unrecorded projection occurs. -/
theorem original_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ R η : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(hη : 0<η)(M K N : ℕ)
    (hN : 32*T*SinhDyadicMass.radius N≤R)(ρ : Fin 4→ℝ)(hρ : ∀i,1<ρ i) :
    AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ R M (AdmissibleShortMinusResonance.middle q T K) 1=
      AdmissibleShortSinhBroadOuter.family χ T Δ R M (AdmissibleShortMinusResonance.middle q T K)+
      principal χ T Δ R M K N ρ+SinhNonprincipalFamily.value χ T Δ R η M K N := by
  rw [SinhRetainedFamilyAssembly.family_split χ hχ hΔ hDT hR M N _ (by
    intro v k hk
    exact le_of_not_gt (Finset.mem_filter.mp hk).2.1) hN,
    shell_family_eq hq χ hχ hΔ hDT hR hη M K N ρ hρ]
  ring

/-- The full actual original retained family differs from its true outer and principal
families by at most T*Q^epsilon, uniformly every admissible inward depth and right contour. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ)(hε : 0<ε)(M : ℕ) : ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧
      ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ R : ℝ)(K N : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T → R₀≤R →
      32*T*SinhDyadicMass.radius N≤R → ∀ρ : Fin 4→ℝ,(∀i,1<ρ i) →
      ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ R M (AdmissibleShortMinusResonance.middle q T K) 1-
        (AdmissibleShortSinhBroadOuter.family χ T Δ R M (AdmissibleShortMinusResonance.middle q T K)+
          principal χ T Δ R M K N ρ)‖≤C*T*((q:ℝ)*T)^ε := by
  obtain ⟨η,C,R₀,hη,_,hC,hR₀,hb⟩ := SinhNonprincipalFamily.exists_bound hA hprime ε hε M
  refine ⟨C,R₀,hC,hR₀,?_⟩
  intro q _ hq χ hχ T Δ R K N hT hΔ hDT hR hN ρ hρ
  rw [original_eq hq χ hχ hΔ (by nlinarith only [hΔ,hDT]) (by linarith only [hR₀,hR]) hη M K N hN ρ hρ,
    add_sub_cancel_left]
  exact hb q hq χ hχ T Δ R K N hT hΔ hDT hR

end DirichletWeylBound.SinhRetainedFamilyDecomposition
