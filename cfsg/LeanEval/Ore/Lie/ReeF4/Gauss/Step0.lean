module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Core0Inst
public import LeanEval.Ore.Lie.ReeF4.Gauss.H1Defs

/-!
# ²F₄ H1, orbit 0 step: `ree4_h1_step0_proof` from `GaussAbstract.step_single`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ree4_h1_step0_proof (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {V T : reeFixed ReeTag.F4 K m} (x : Fin 12 → K) (hV : V ∈ reeF4V m K)
    (hT : T ∈ reeTorusPart ReeTag.F4 K m) (hx0 : x 0 ≠ 0) :
    ∃ kk V' T' U' : reeFixed ReeTag.F4 K m, V' ∈ reeF4V m K ∧ T' ∈ reeTor1 hK ∧
      U' ∈ reeUnipPart ReeTag.F4 K m ∧ kk * (V * T * ucElt hK x) * kk⁻¹ = V' * T' * U' := by
  obtain ⟨u, v, huv⟩ := exists_eq_reeTorus_mul hK hT T.2
  have hT' : T = reeTorusHom m hK fi_zero_mem_longSet u * reeTorusHom m hK fi_one_mem_longSet v :=
    Subtype.ext huv
  obtain ⟨s, hs⟩ : ∃ s : Kˣ, sigmaUnitHom m K s = u := by
    have : Function.Surjective (sigmaUnitHom m K) := by
      have hi : Function.Injective (sigmaHom m K) := (sigmaHom m K).injective
      have hs : Function.Surjective (sigmaHom m K) := Finite.surjective_of_injective hi
      intro w
      obtain ⟨c, hc⟩ := hs (w : K)
      refine ⟨Units.mk0 c ?_, Units.ext ?_⟩
      · intro h0; rw [h0, map_zero] at hc; exact w.ne_zero hc.symm
      · simpa [sigmaUnitHom] using hc
    exact this u
  set T0' := reeTorusHom m hK fi_one_mem_longSet v with hT0'
  have hT0'tor : T0' ∈ reeTorusPart ReeTag.F4 K m :=
    reeTorusSub_le_reeTorusPart hK fi_one_mem_longSet ⟨v, rfl⟩
  have e0 : tor0 hK s = reeTorusHom m hK fi_zero_mem_longSet u := by
    show reeTorusHom m hK fi_zero_mem_longSet (sigmaUnitHom m K s) = _
    rw [hs]
  have hTe : T = tor0 hK s * T0' := by
    rw [e0]; exact hT'
  obtain ⟨q, hq, b, hqb⟩ := pos_decomp0 hK (ucElt_mem_unip hK x)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [x0_zero hK, mul_one] at hqb
    exact ucElt_not_mem_rad0 hK x hx0 (hqb ▸ hq)
  have hK3 : 3 < Nat.card K := by
    rw [hK]
    calc 3 < 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨kk, -, V', U', hV', hU', e⟩ := GaussAbstract.step_single (D := core0 hK) (0 : Fin 1)
    hK3 s hT0'tor hV (ucElt_mem_unip hK x) hb ⟨q, hq, hqb⟩
  refine ⟨kk, V', T0', U', hV', ⟨v, rfl⟩, hU', ?_⟩
  rw [hTe]
  exact e

end CFSG.LeanEval.Ore
