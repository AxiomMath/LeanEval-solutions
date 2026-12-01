module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhOriginalPrincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedNormAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhRetainedPrincipalAssembly
open Complex Real ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- A genuine inward depth combines the full original principal and nonprincipal
families. The literal original outer term is still displayed separately. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (η E : ℝ)(hη : 0<η)(hE : 0<E)(M : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ : ℝ,∀K : ℕ,
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 1‖≤
      C*T*((q:ℝ)*T)^E+
        ‖AdmissibleShortSinhBroadOuter.family χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K)‖ := by
  obtain ⟨ε,Cp,Rp,hε,hε2,hCp,hRp,hp⟩ := SinhOriginalPrincipalFamily.exists_bound η E hη hE M
  obtain ⟨Cn,Rn,hCn,hRn,hn⟩ := SinhRetainedFamilyDecomposition.exists_bound hA hprime E hE M
  refine ⟨Cn+Cp,max Rn Rp,by positivity,hRn.trans (le_max_left _ _),?_⟩
  intro q _ hq χ hχ T Δ K hT hΔ hDT hR
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  let R := ((q:ℝ)*T)^η
  have hRnR : Rn≤R := (le_max_left _ _).trans hR
  have hRpR : Rp≤R := (le_max_right _ _).trans hR
  have hR0 : 0<R := by linarith only [hRn,hRnR]
  obtain ⟨N,hN⟩ := SinhDyadicMass.exists_depth (X:=16*T) (by positivity) hR0
  have hN' : 32*T*SinhDyadicMass.radius N≤R := by nlinarith only [hN]
  have hρ (i : Fin 4) : 1<(1+(1/2-ε):ℝ) := by linarith only [hε2]
  have hd := hn q hq χ hχ T Δ R K N hT hΔ hDT hRnR hN' (fun _=>1+(1/2-ε)) hρ
  have hp' := hp q hq χ hχ T Δ K N hT hΔ hDT hRpR
  have hh := SinhRetainedNormAssembly.bound _ _ _ hd hp'
  convert hh using 1
  ring

end DirichletWeylBound.SinhRetainedPrincipalAssembly
