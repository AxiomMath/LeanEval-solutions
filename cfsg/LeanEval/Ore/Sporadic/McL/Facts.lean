module

public import LeanEval.Ore.Sporadic.McL.Chain
public import LeanEval.Ore.Sporadic.McL.Data
public import LeanEval.Ore.Sporadic.CertKit.Chain

/-!
# McL: instantiating `CertKit.GpFacts` from the corpus chain certificate
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open Equiv CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CertificateChecks.KernelSpor.McLK
  CFSG.KS.PEnum CFSG.Sporadic.McL CFSG.Sporadic.McL.Native CFSG.Sporadic.Th
  CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem AL_list : (List.range 275).map (r32 AL) = alphaL := by decide +kernel
theorem BE_list : (List.range 275).map (r32 BE) = betaL := by decide +kernel

theorem lp_ρ (g : J) (T : ℕ → ℕ) (hT : ∀ x, x < 275 → idx 275 g x = T x) :
    Sporadic.lp (ρ g) = (List.range 275).map T := by
  apply List.ext_getElem
  · simp [Sporadic.lp]
  · intro i h1 h2
    have hi : i < 275 := by simpa [Sporadic.lp] using h1
    simp only [Sporadic.lp, List.getElem_map, List.getElem_finRange, List.getElem_range]
    rw [← hT i hi, ← ρ_val g i hi]
    rfl

theorem cdA : cd (ρ a) = codeL 275 alphaL := by
  unfold cd
  rw [lp_ρ a (r32 AL) (fun x hx => idx_a x hx), AL_list]

theorem cdB : cd (ρ b) = codeL 275 betaL := by
  unfold cd
  rw [lp_ρ b (r32 BE) (fun x hx => idx_b x hx), BE_list]

theorem cd_ρ_a : data.E.PR data.CA (ρ a) := by
  show data.CA = cd (ρ a)
  rw [cdA]; decide +kernel

theorem cd_ρ_b : data.E.PR data.CB (ρ b) := by
  show data.CB = cd (ρ b)
  rw [cdB]; decide +kernel

theorem cd_ρ_a_inv : data.E.PR data.CAi (ρ a)⁻¹ := by
  have : (ρ a)⁻¹ = ρ a := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← sq, a_sq, map_one]
  show data.CAi = cd (ρ a)⁻¹
  rw [this, cdA]; decide +kernel

theorem cd_ρ_b_inv : data.E.PR data.CBi (ρ b)⁻¹ := by
  have : (ρ b)⁻¹ = ρ b * (ρ b * (ρ b * ρ b)) := by
    apply inv_eq_of_mul_eq_one_right
    have h := congrArg ρ b_pow
    rw [map_pow, map_one] at h
    calc ρ b * (ρ b * (ρ b * ρ b)) * ρ b = ρ b ^ 5 := by simp [pow_succ, mul_assoc]
      _ = 1 := h
  show data.CBi = cd (ρ b)⁻¹
  rw [this, cd_mul, cd_mul, cd_mul, cdB]
  decide +kernel

theorem app_ρ (g : J) (j : ℕ) : app (ρ g) j = idx 275 g j := by
  by_cases hj : j < 275
  · simp [app, hj, ρ_val g j hj]
  · simp [app, hj, idx_of_not_lt g hj]

@[expose] noncomputable def orbOK : Bool :=
  (List.range 6).all fun i => (List.range (CNTJ i)).all fun k =>
    (data.Olit.getD i []).contains (r32 (PTSJ i) k)

end CFSG.LeanEval.Ore.McLS
