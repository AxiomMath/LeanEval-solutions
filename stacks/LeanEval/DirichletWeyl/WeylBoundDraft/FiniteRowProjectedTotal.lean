module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowTotalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteRowProjectedTotal
open Classical Complex

lemma total (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    (∑ c,PeriodicRowLFunction.mass q (FiniteRowCharacterProjection.project q K ψ) c)=
      ((q:ℕ).totient:ℂ)⁻¹*(∑ u : (ZMod q)ˣ,ψ (u:ZMod q))*(∑ c,∑ d,K c d) := by
  simp only [PeriodicRowLFunction.mass,FiniteRowCharacterProjection.project,←Finset.mul_sum]
  have hs (c : ZMod q) :
      (∑ d,∑ u : (ZMod q)ˣ,ψ (u:ZMod q)*K ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d))=
        ∑ u : (ZMod q)ˣ,∑ d,ψ (u:ZMod q)*K ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d) := Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,FiniteRowTotalMass.sum_unit,←Finset.sum_mul]
  ring

lemma sum_units (q : ℕ+) (ψ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ,ψ (u:ZMod q))=if ψ=1 then ((q:ℕ).totient:ℂ) else 0 := by
  by_cases hψ : ψ=1
  · subst ψ
    simp [ZMod.card_units_eq_totient]
  · rw [ite_eq_right hψ]
    obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hψ
    have he := Equiv.sum_comp (Equiv.mulLeft u) (fun a : (ZMod q)ˣ=>ψ (a:ZMod q))
    change (∑ a : (ZMod q)ˣ,ψ ((u*a:(ZMod q)ˣ):ZMod q))=∑ a : (ZMod q)ˣ,ψ (a:ZMod q) at he
    simp only [Units.val_mul,map_mul,←Finset.mul_sum] at he
    exact eq_zero_of_mul_eq_self_left hu he

lemma total_eq (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    (∑ c,PeriodicRowLFunction.mass q (FiniteRowCharacterProjection.project q K ψ) c)=
      if ψ=1 then (∑ c,∑ d,K c d) else 0 := by
  rw [total,sum_units]
  split_ifs
  · rw [inv_mul_cancel₀ (FiniteRowCharacterProjection.totient_ne_zero q),one_mul]
  · simp only [mul_zero,zero_mul]

end DirichletWeylBound.FiniteRowProjectedTotal
