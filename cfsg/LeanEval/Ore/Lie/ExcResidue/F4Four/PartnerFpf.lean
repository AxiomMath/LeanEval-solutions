module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.SwapOmega

/-!
# F4(4): fixed-point-freeness of the partners (piece (c) glue)

* `partner_false_fpf`: `c⁻¹` is fixed-point-free on a subgroup iff `c` is.
* `partner_true_fpf`: if `c` is fixed-point-free on `U⁻` then `ω c⁻¹ ω⁻¹` is fixed-point-free on `U`
  (`ω = ṅ_{omegaWord}` swaps the radicals).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue

theorem conj_surj {G : Type*} [Group G] [Finite G] (H H' : Subgroup G) (ω : G)
    (h1 : ∀ y ∈ H, ω * y * ω⁻¹ ∈ H') (h2 : ∀ y ∈ H', ω * y * ω⁻¹ ∈ H) :
    ∀ y ∈ H, ∃ y' ∈ H', ω * y' * ω⁻¹ = y := by
  let f : H' → H := fun y => ⟨ω * y * ω⁻¹, h2 y y.2⟩
  let g : H → H' := fun y => ⟨ω * y * ω⁻¹, h1 y y.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [f, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  have hg : Function.Injective g := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [g, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  have hle : Nat.card H ≤ Nat.card H' := Nat.card_le_card_of_injective g hg
  have hbij := hf.bijective_of_nat_card_le hle
  intro y hy
  obtain ⟨y', hy'⟩ := hbij.2 ⟨y, hy⟩
  exact ⟨y', y'.2, congrArg Subtype.val hy'⟩

theorem partner_false_fpf {G : Type*} [Group G] (H : Subgroup G) (c : G)
    (hc : ∀ y ∈ H, c * y = y * c → y = 1) : ∀ y ∈ H, c⁻¹ * y = y * c⁻¹ → y = 1 := by
  intro y hy h
  apply hc y hy
  have := congrArg (fun z => c * z * c) h
  simpa [mul_assoc] using this.symm

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem partner_true_fpf (c : ModGL Tag.F4 K)
    (hc : ∀ y ∈ oppRadical Tag.F4 K J4, c * y = y * c → y = 1) :
    ∀ y ∈ parabolicRadical Tag.F4 K J4,
      (nWord Tag.F4 K omegaWord * c⁻¹ * (nWord Tag.F4 K omegaWord)⁻¹) * y =
        y * (nWord Tag.F4 K omegaWord * c⁻¹ * (nWord Tag.F4 K omegaWord)⁻¹) → y = 1 := by
  haveI : Finite (ModGL Tag.F4 K) := finite_modGL
  intro y hy h
  obtain ⟨y', hy', rfl⟩ := conj_surj (parabolicRadical Tag.F4 K J4) (oppRadical Tag.F4 K J4)
    (nWord Tag.F4 K omegaWord) (fun y hy => swap_omega_radical y hy)
    (fun y hy => swap_omega_opp y hy) y hy
  have hcomm : c⁻¹ * y' = y' * c⁻¹ := by
    have := congrArg (fun z => (nWord Tag.F4 K omegaWord)⁻¹ * z * nWord Tag.F4 K omegaWord) h
    simpa [mul_assoc] using this
  have h1 := partner_false_fpf _ c hc y' hy' hcomm
  rw [h1]; simp

end CFSG.LeanEval.Ore.ExcResidue.F4Four
