module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalPacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BroadPhysicalCutoffBudget
open Real

/-- The actual support polynomial appearing in the summed physical R errors. -/
def polynomial (N : Fin 4 → ℕ) : ℝ :=
  ((∏i,8*(N i+1):ℕ):ℝ)*(∏i,(4*((N i:ℝ)+1))^2)

lemma polynomial_eq (N : Fin 4 → ℕ) :
    polynomial N=(2:ℝ)^28*(∏i,((N i:ℝ)+1))^3 := by
  simp only [polynomial,Fin.prod_univ_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

lemma broad_card_eq (N : Fin 4 → ℕ) :
    ((PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs N)).card:ℝ)=
      16*(∏i,((N i:ℝ)+1)) := by
  rw [AdmissibleShortSmallXCount.card_box]
  simp only [AdmissibleShortBroadPhysicalMass.cutoffs,Fin.prod_univ_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  norm_num [h3]
  ring

lemma actual_product_le {q : ℕ}[NeZero q]{T : ℝ}(hQ : 2≤(q:ℝ)*T)(M : ℕ) :
    (∏i,((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤
      16*((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M := by
  have h := AdmissibleShortBroadPhysicalCount.cutoff_card_bound hQ M
  rw [broad_card_eq] at h
  linarith

/-- The true broad cutoff count and all physical dilation losses together cost
only three times the original four-coordinate cutoff exponent. -/
theorem actual_le {q : ℕ}[NeZero q]{T : ℝ}(hQ : 2≤(q:ℝ)*T)(M : ℕ) :
    polynomial (AdmissibleShortHFullFamily.cutoffs q T M)≤
      (2:ℝ)^40*((q:ℝ)*T)^(3*AdmissibleShortSmallXCount.exponent M) := by
  have hQ0 : 0≤(q:ℝ)*T := by linarith
  rw [polynomial_eq]
  calc
    _ ≤ (2:ℝ)^28*(16*((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M)^3 := by
      gcongr
      exact actual_product_le hQ M
    _ = (2:ℝ)^40*(((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M)^3 := by ring
    _ = _ := by
      congr 1
      rw [←Real.rpow_natCast,←Real.rpow_mul hQ0]
      congr 1
      push_cast
      ring

end DirichletWeylBound.BroadPhysicalCutoffBudget
