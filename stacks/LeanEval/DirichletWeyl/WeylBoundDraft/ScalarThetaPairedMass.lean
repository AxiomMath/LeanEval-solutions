module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScalarThetaPairedMass
open Matrix UpperHalfPlane Set MeasureTheory
open TernaryThetaPrincipalDomain TernaryThetaInvariant CuspCompactCore
open TernaryThetaDomainPairing (AllCuspDecay)
open scoped MatrixGroups

def pairedMass (P : ℍ → ℍ → ℝ) (F : ℍ → ℂ) (z τ : ℍ) : ℝ := ‖F z‖^2*P z τ

lemma compact_bound (P : ℍ → ℍ → ℝ) (F : ℍ → ℂ) (hF : Continuous F)
    (hP : ∀z τ,0≤P z τ) {K : Set ℍ} (hK : IsCompact K) {δ : ℝ}
    (hb : ∃ C : ℝ,0≤C ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → P z τ≤C) :
    ∃B : ℝ,0≤B ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → pairedMass P F z τ≤B := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨D,hD⟩ := (hK.image hF.norm).bddAbove
  refine ⟨(max D 0)^2*C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro z hz τ hτ
  have hf : ‖F z‖≤max D 0 := (hD ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf 2) (h z hz τ hτ) (hP z τ) (sq_nonneg _)

lemma tile_bound (P : ℍ → ℍ → ℝ) (F : ℍ → ℂ) (hF : Continuous F)
    (hP : ∀z τ,0≤P z τ) (σ : SL(2,ℤ)) (d : ℕ) {δ : ℝ}
    (hcompact : ∀K : Set ℍ,IsCompact K → ∃ C : ℝ,0≤C ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → P z τ≤C)
    (hcusp : ∃ C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im → P (σ • z) τ≤C*z.im^d)
    {A b Y : ℝ} (hb : 0<b)
    (hdecay : ∀z : ℍ,Y≤z.im → ‖F (σ • z)‖≤A*Real.exp (-b*z.im)) :
    ∃B : ℝ,0≤B ∧ ∀z∈ModularGroup.fd,∀τ : ℍ,δ≤τ.im → pairedMass P F (σ • z) τ≤B := by
  obtain ⟨C,hC,h⟩ := hcusp
  let H := max 1 Y
  have hσ : Continuous (fun z : ℍ=>σ • z) := by
    simp_rw [←realMatrix_smul]
    exact continuous_const_smul _
  obtain ⟨D,hD,hcore⟩ := compact_bound P F hF hP ((truncated_compact H).image hσ)
    (hcompact _ ((truncated_compact H).image hσ))
  let B := D+A^2*C*((d.factorial:ℕ):ℝ)/(2*b)^d
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro z hz τ hτ
  by_cases hzH : z.im≤H
  · exact (hcore (σ • z) ⟨z,⟨hz,hzH⟩,rfl⟩ τ hτ).trans (le_add_of_nonneg_right (by positivity))
  · have hy : 1≤z.im := (le_max_left 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    have hY : Y≤z.im := (le_max_right 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
    have hf := pow_le_pow_left₀ (norm_nonneg _) (hdecay z hY) 2
    have he : (Real.exp (-b*z.im))^2=Real.exp (-(2*b)*z.im) := by
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow,he] at hf
    calc
      pairedMass P F (σ • z) τ≤(A^2*Real.exp (-(2*b)*z.im))*(C*z.im^d) :=
        mul_le_mul hf (h z hz.2 hy τ hτ) (hP _ _) (by positivity)
      _=(A^2*C)*(z.im^d*Real.exp (-(2*b)*z.im)) := by ring
      _≤(A^2*C)*((d.factorial:ℝ)/(2*b)^d) :=
        mul_le_mul_of_nonneg_left (TernaryThetaCuspPairing.polynomial_exp_bound
          (show 0<2*b by positivity) d z.im_pos.le) (mul_nonneg (sq_nonneg _) hC)
      _=A^2*C*(d.factorial:ℝ)/(2*b)^d := by ring
      _≤B := le_add_of_nonneg_left hD

/-- Uniform paired mass on the actual original principal domain, using its genuine finite tile cover. -/
lemma domain_bound (N : ℕ) [NeZero N] (P : ℍ → ℍ → ℝ) (F : ℍ → ℂ) (hF : Continuous F)
    (hP : ∀z τ,0≤P z τ) (hd : AllCuspDecay F) (d : ℕ) {δ : ℝ}
    (hcompact : ∀K : Set ℍ,IsCompact K → ∃ C : ℝ,0≤C ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → P z τ≤C)
    (hcusp : ∀σ : SL(2,ℤ),∃ C : ℝ,0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im →
      ∀τ : ℍ,δ≤τ.im → P (σ • z) τ≤C*z.im^d) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain N,∀τ : ℍ,δ≤τ.im → pairedMass P F z τ≤B := by
  classical
  let : Fintype (HyperbolicQuotient.EffectiveModular ⧸ group N) := Fintype.ofFinite _
  have hi (i : HyperbolicQuotient.EffectiveModular ⧸ group N) :
      ∃B : ℝ,0≤B ∧ ∀z∈ModularGroup.fd,∀τ : ℍ,δ≤τ.im →
        pairedMass P F (TernaryThetaDomainPairing.tileMatrix N i • z) τ≤B := by
    obtain ⟨A,hA,b,hb,Y,h⟩ := hd (TernaryThetaDomainPairing.tileMatrix N i)
    exact tile_bound P F hF hP _ d hcompact (hcusp _) hb h
  choose B hB h using hi
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _=>hB i),?_⟩
  intro z hz τ hτ
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
  simpa only [TernaryThetaDomainPairing.tileMatrix_smul] using
    (h i w (ModularGroup.fdo_subset_fd hw) τ hτ).trans
      (Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i))

end DirichletWeylBound.ScalarThetaPairedMass
