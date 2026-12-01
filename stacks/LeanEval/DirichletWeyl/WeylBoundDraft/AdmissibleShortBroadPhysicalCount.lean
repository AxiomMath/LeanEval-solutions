module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadPhysicalCount
open Real

lemma cutoff_card_bound {q : ℕ}[NeZero q]{T : ℝ}(hQ : 2≤(q:ℝ)*T)(M : ℕ) :
    ((PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M))).card:ℝ)≤256*((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by linarith
  have hf : (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)≤
      ((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ) := Nat.floor_le (by positivity)
  have hm : (AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)≤
      ((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by
    exact (Nat.floor_le (by positivity : 0≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M/(q:ℝ))).trans
      (div_le_self (by positivity) hq)
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hf1 : 1≤((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ) :=
    Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)
  have hm1 : 1≤((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by
    apply Real.one_le_rpow (by linarith)
    unfold AdmissibleShortFiniteRestriction.modulusOrder
    positivity
  have hf' : 2*((AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)+1)≤
      4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ) := by linarith
  have hm' : 2*((AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)+1)≤
      4*((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M := by linarith
  rw [AdmissibleShortSmallXCount.card_box]
  simp only [AdmissibleShortBroadPhysicalMass.cutoffs,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  change (2*((AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)+1))*
    (2*((AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)+1))*
    (2*((AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ)+1))*
    (2*((AdmissibleShortHFullFamily.modulusCutoff q T M:ℝ)+1))≤_
  calc
    _ ≤ (4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        (4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        (4*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))*
        (4*((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M) := by gcongr
    _ = 256*((((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ))^3*
        ((q:ℝ)*T)^AdmissibleShortFiniteRestriction.modulusOrder M) := by ring
    _ = _ := by
      congr 1
      rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le,←Real.rpow_add hQ0]
      congr 1
      unfold AdmissibleShortSmallXCount.exponent
      ring

end DirichletWeylBound.AdmissibleShortBroadPhysicalCount
