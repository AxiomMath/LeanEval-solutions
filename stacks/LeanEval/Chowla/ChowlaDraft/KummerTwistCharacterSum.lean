module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerTwistFibers
public import LeanEval.Chowla.ChowlaDraft.TwistedFiberCharacterSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Actual Kummer twist counts recover finite character sums with the exact normalization. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F]

/-- True twist counts indexed by classes; the inverse representative matches the Frobenius class. -/
def kummerClassTwistCount {A : Type*} (m : ℕ) (f : A → Fˣ) (g : KummerClasses F m) : ℕ :=
  kummerTwistCount F m f (Quotient.out g)⁻¹

/-- These are the actual point counts with precisely the finite-map fiber normalization. -/
theorem kummerClassTwistCount_eq_twistedFiberCount {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (g : KummerClasses F m) :
    kummerClassTwistCount F m f g = twistedFiberCount (fun x => kummerClass F m (f x)) g := by
  classical
  rw [kummerClassTwistCount,kummerTwistCount_eq_fiber F hm,map_inv,inv_inv]
  have he : kummerClass F m (Quotient.out g)=g := QuotientGroup.out_eq' g
  rw [he,twistedFiberCount]
  have hc : Fintype.card (KummerClasses F m)=m := by
    rw [←Nat.card_eq_fintype_card,card_kummerClasses F hm]
  rw [hc]
  congr 1
  exact @Nat.card_eq_fintype_card {x : A // kummerClass F m (f x)=g}
    (@Subtype.fintype A (fun x => kummerClass F m (f x)=g)
      (fun x => Classical.propDecidable _) inferInstance)

/-- Summing all true twist counts gives m times the base cardinality. -/
theorem sum_kummerClassTwistCount {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) :
    (∑ g, kummerClassTwistCount F m f g)=m*Fintype.card A := by
  simp_rw [kummerClassTwistCount_eq_twistedFiberCount F hm]
  rw [sum_twistedFiberCount,←Nat.card_eq_fintype_card,card_kummerClasses F hm]

/-- Weighting true twist counts recovers the actual class-character sum. -/
theorem normalized_kummer_twist_character_sum {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (χ : KummerClasses F m →* ℂ) :
    (m : ℂ)⁻¹*(∑ g, χ g*(kummerClassTwistCount F m f g : ℂ)) =
      ∑ x, χ (kummerClass F m (f x)) := by
  have hc : Fintype.card (KummerClasses F m)=m := by
    rw [←Nat.card_eq_fintype_card,card_kummerClasses F hm]
  simpa only [kummerClassTwistCount_eq_twistedFiberCount F hm,hc] using
    normalized_twistedFiberCount_eq_sum (fun x => kummerClass F m (f x)) χ

/-- A one-sided bound on the true Kummer twist counts implies character cancellation. -/
theorem norm_kummer_character_sum_le_sqrt {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (χ : KummerClasses F m →* ℂ) (hχ : χ≠1)
    {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (kummerClassTwistCount F m f g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, χ (kummerClass F m (f x))‖≤(c+d)*Real.sqrt Q := by
  apply norm_character_fiber_sum_le_sqrt (fun x => kummerClass F m (f x)) χ hχ hQ hd ?_ hbase
  intro g
  rw [←kummerClassTwistCount_eq_twistedFiberCount F hm]
  exact hupper g

/-- Any unit character killed by m descends to the genuine power quotient. -/
theorem exists_kummer_quotient_character {m : ℕ} (χ : Fˣ →* ℂ)
    (hpow : ∀ a : Fˣ, χ a^m=1) :
    ∃ ψ : KummerClasses F m →* ℂ, ψ.comp (kummerClass F m)=χ := by
  have hker : kummerPowerSubgroup F m≤χ.ker := by
    rintro a ⟨b,hb⟩
    change χ a=1
    rw [←hb]
    change χ (b^m)=1
    rw [map_pow]
    exact hpow b
  exact ⟨QuotientGroup.lift (kummerPowerSubgroup F m) χ hker,rfl⟩

/-- Weighting the genuine twists with unit-character values recovers the original sum. -/
theorem normalized_kummer_unit_character_sum {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (χ : Fˣ →* ℂ)
    (hpow : ∀ a : Fˣ, χ a^m=1) :
    (m : ℂ)⁻¹*(∑ g : KummerClasses F m, χ (Quotient.out g)*(kummerClassTwistCount F m f g : ℂ)) =
      ∑ x, χ (f x) := by
  obtain ⟨ψ,hψ⟩ := exists_kummer_quotient_character F χ hpow
  have he (a : Fˣ) : ψ (kummerClass F m a)=χ a := congrArg (fun φ : Fˣ →* ℂ => φ a) hψ
  have ho (g : KummerClasses F m) : χ (Quotient.out g)=ψ g := by
    calc
      _ = ψ (kummerClass F m (Quotient.out g)) := (he _).symm
      _ = _ := congrArg ψ (QuotientGroup.out_eq' g)
  simpa only [ho,he] using normalized_kummer_twist_character_sum F hm f ψ

/-- The same true-count estimate bounds any nonprincipal unit character killed by m. -/
theorem norm_kummer_unit_character_sum_le_sqrt {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (χ : Fˣ →* ℂ) (hχ : χ≠1)
    (hpow : ∀ a : Fˣ, χ a^m=1) {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (kummerClassTwistCount F m f g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, χ (f x)‖≤(c+d)*Real.sqrt Q := by
  obtain ⟨ψ,hψ⟩ := exists_kummer_quotient_character F χ hpow
  have he (a : Fˣ) : ψ (kummerClass F m a)=χ a := congrArg (fun φ : Fˣ →* ℂ => φ a) hψ
  have hψ1 : ψ≠1 := by
    intro hp
    apply hχ
    ext a
    simpa only [hp,MonoidHom.one_apply] using (he a).symm
  simpa only [he] using norm_kummer_character_sum_le_sqrt F hm f ψ hψ1 hQ hd hupper hbase

end
end ChowlaAndTwinPrimeOverFqT
