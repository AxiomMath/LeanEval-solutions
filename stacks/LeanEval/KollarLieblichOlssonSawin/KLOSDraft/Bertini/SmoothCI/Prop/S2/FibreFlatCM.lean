module

public import StacksFrontier.RingTheory.CohenMacaulay.MvPolynomial
public import StacksFrontier.RingTheory.Depth.Dimension

set_option maxSynthPendingDepth 3

/-!
# Localizations of polynomial rings over a field are Cohen–Macaulay
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2.FibreFlatCM

theorem isMCM_field_localization {k : Type*} [Field k] (p : Ideal k) [p.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have hp : p = ⊥ := Ideal.eq_bot_of_prime p
  have hdim : ringKrullDim (Localization.AtPrime p) = 0 := by
    have hmap : Ideal.map (algebraMap k (Localization.AtPrime p)) p = ⊥ := by
      refine (Ideal.map_eq_bot_iff_le_ker _).mpr fun x hx => ?_
      have hx0 : x ∈ (⊥ : Ideal k) := hp ▸ hx
      rw [Ideal.mem_bot.mp hx0]; exact zero_mem _
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), hmap]
    simp
  have hle := Module.depth_le_supportDim (Localization.AtPrime p)
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)
    (by simpa using (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  rw [Module.supportDim_self_eq_ringKrullDim, hdim] at hle
  unfold Module.IsMaximalCohenMacaulay
  rw [hdim]
  have : Module.depth (Localization.AtPrime p) (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) = 0 := by
    have : (Module.depth (Localization.AtPrime p) (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞) := hle
    exact le_antisymm (by exact_mod_cast this) bot_le
  rw [this]; rfl

theorem isMCM_mvPolynomial_localization {k ι : Type*} [Field k] [Finite ι]
    (q : Ideal (MvPolynomial ι k)) [q.IsPrime] (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [IsLocalization.AtPrime S q] [IsLocalRing S] :
    Module.IsMaximalCohenMacaulay S S :=
  Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial
    (fun p _ => isMCM_field_localization p) q S

end KLOS.Bertini.SmoothCI.S2.FibreFlatCM

end
