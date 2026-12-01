module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortWeightedFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortWeightedModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortWeightedDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortModulusBoundary
open Complex Real AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli AdmissibleShortFiniteBlocks
open AdmissibleShortFiniteRestriction

/-- An actual bounded smooth modulus boundary contributes arbitrarily little after raising
M. The original full frequency cube, including all zero strata, is retained. -/
theorem exists_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀(b : Bool)(ω : ℕ→ℝ),(∀r,|ω r|≤1) →
      (∀r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),ω r≠0 →
        ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*(r+1):ℕ):ℝ)) →
      ‖∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),(ω r:ℂ)*
        ∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyExponent M) b v‖≤
          C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  have hL : 0≤modulusOrder M+2 := by unfold modulusOrder;positivity
  obtain ⟨C,hC,hc⟩ := AdmissibleShortWeightedModulus.exists_bound
  obtain ⟨D,hD,hd⟩ := AdmissibleShortWeightedDyadic.exists_finite_error ((M:ℝ)+1) (modulusOrder M+2) (by positivity) hL
  obtain ⟨E,hE,he⟩ := AdmissibleShortWeightedFrequency.exists_error ((M:ℝ)-182) (modulusOrder M+2) hL
    (frequencyExponent M) (AdmissibleShortWeightedFrequency.broad_order M)
  refine ⟨C+D+E,by positivity,?_⟩
  intro q iq χ T Δ hΔ hDT hQ b ω hω hsupp
  have hDT' : Δ≤T := by nlinarith
  let X : ℂ := ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),(ω r:ℂ)*∑'v,block (r:=r+1) χ T Δ b v
  let Y : ℂ := ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),(ω r:ℂ)*∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v
  let Z : ℂ := ∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),(ω r:ℂ)*∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyExponent M) b v
  have hX : ‖X‖≤C*((q:ℝ)*T)^(182-(M:ℝ)) :=
    (hc M χ b T Δ hΔ hDT' _ ω hω hsupp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le)
  have hXY : ‖X-Y‖≤D*((q:ℝ)*T)^(182-(M:ℝ)) :=
    (hd q χ T Δ hΔ hDT hQ b ω hω).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hD.le)
  have hYZ : ‖Y-Z‖≤E*((q:ℝ)*T)^(182-(M:ℝ)) := by
    simpa only [neg_sub] using he q χ T Δ hΔ hDT hQ b ω hω
  change ‖Z‖≤_
  have htri : ‖Z‖≤‖Y-Z‖+‖X-Y‖+‖X‖ := by
    have hz : Z=(Z-Y)+(Y-X)+X := by ring
    calc
      ‖Z‖=‖(Z-Y)+(Y-X)+X‖ := congrArg norm hz
      _ ≤ ‖Z-Y‖+‖Y-X‖+‖X‖ := (norm_add_le ((Z-Y)+(Y-X)) X).trans
        (add_le_add (norm_add_le (Z-Y) (Y-X)) (le_refl ‖X‖))
      _ = _ := by rw [norm_sub_rev Z Y,norm_sub_rev Y X]
  exact htri.trans (by nlinarith)

end DirichletWeylBound.AdmissibleShortModulusBoundary
