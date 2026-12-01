module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingPairCRT

open Complex CharacterCRT InducingPairData

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Raising the level preserves an even character. -/
theorem changeLevel_even {a b : ℕ} (hab : a ∣ b) (χ : DirichletCharacter ℂ a)
    (hχ : χ.Even) : (χ.changeLevel hab).Even := by
  change (χ.changeLevel hab) (-1) = 1
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hab (-1 : (ZMod b)ˣ)
  simp only [Units.val_neg, Units.val_one, ZMod.cast_neg hab, ZMod.cast_one hab] at h
  exact h.trans hχ

/-- CRT assembles even inducing data with the exact conductor-product divisibility. -/
theorem assemble (hmn : m.Coprime n) (χ ψ : DirichletCharacter ℂ (m*n))
    (hleft : Admissible (leftFactor (ZMod.chineseRemainder hmn) χ)
      (leftFactor (ZMod.chineseRemainder hmn) ψ))
    (hright : Admissible (rightFactor (ZMod.chineseRemainder hmn) χ)
      (rightFactor (ZMod.chineseRemainder hmn) ψ)) : Admissible χ ψ := by
  obtain ⟨μm,νm,hm,hψm,hcm,hμm,hνm⟩ := hleft
  obtain ⟨μn,νn,hn,hψn,hcn,hμn,hνn⟩ := hright
  let fm := DirichletCharacter.changeLevel (m.dvd_mul_right n) (R:=ℂ)
  let fn := DirichletCharacter.changeLevel (n.dvd_mul_left m) (R:=ℂ)
  let μ := fm μm * fn μn
  let ν := fm νm * fn νn
  refine ⟨μ,ν,?_,?_,?_,?_,?_⟩
  · have he := eq_changeLevel_mul hmn χ
    change χ = fm (leftFactor (ZMod.chineseRemainder hmn) χ) *
      fn (rightFactor (ZMod.chineseRemainder hmn) χ) at he
    rw [he, mul_pow, ← map_pow, ← map_pow, ← hm, ← hn, map_mul, map_mul]
    dsimp [μ,ν]
    ac_rfl
  · have he := eq_changeLevel_mul hmn ψ
    change ψ = fm (leftFactor (ZMod.chineseRemainder hmn) ψ) *
      fn (rightFactor (ZMod.chineseRemainder hmn) ψ) at he
    rw [he,hψm,hψn,map_mul,map_mul,map_inv,map_inv]
    dsimp [μ,ν]
    simp only [mul_inv_rev]
    ac_rfl
  · have hμ : μ.conductor ∣ μm.conductor*μn.conductor := by
      have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (fm μm) (fn μn)
      simpa only [fm,fn,DirichletCharacter.conductor_changeLevel] using h.trans (Nat.lcm_dvd_mul _ _)
    have hν : ν.conductor ∣ νm.conductor*νn.conductor := by
      have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (fm νm) (fn νn)
      simpa only [fm,fn,DirichletCharacter.conductor_changeLevel] using h.trans (Nat.lcm_dvd_mul _ _)
    apply (Nat.mul_dvd_mul hμ hν).trans
    have e : μm.conductor * μn.conductor * (νm.conductor * νn.conductor) =
        μm.conductor * νm.conductor * (μn.conductor * νn.conductor) := by ring
    rw [e]
    exact Nat.mul_dvd_mul hcm hcn
  · change (fm μm * fn μn) (-1) = 1
    rw [MulChar.mul_apply, changeLevel_even _ μm hμm, changeLevel_even _ μn hμn, mul_one]
  · change (fm νm * fn νn) (-1) = 1
    rw [MulChar.mul_apply, changeLevel_even _ νm hνm, changeLevel_even _ νn hνn, mul_one]

end DirichletWeylBound.InducingPairCRT
