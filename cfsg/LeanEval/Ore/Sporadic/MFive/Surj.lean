module

public import CFSG.Certificates.Kernel.MonsterPcFive.CensusConj
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Surjectivity of `z ↦ [c, z]` on the Sylow 5-subgroup of the Monster

`pcomm_surj`: if conjugation by `c` acts on the pc model of `P` as the fixed-point-free automorphism
`autW 2` (fixed-point freeness checked in `MFive/FFAll`), then the map `z ↦ c z c⁻¹ z⁻¹` is an
injective, hence (finiteness) surjective, self-map of `P`, so every element of `P` is a commutator `[c, z]`.
-/

public section

namespace CFSG.KC.MonPcFive

open Subgroup

variable {G : Type*} [Group G] [Finite G] {u2 u1 : G} {b : Fin 6 → G} {x : G}

/-- If conjugation by `c` acts on the pc generators of `P` as the automorphism `autW 2` and that
automorphism has no non-trivial fixed point, then every element of `P` is `[c, z]` with `z ∈ P`. -/
theorem pcomm_surj (H : PcHyp u2 u1 b x) (C : TabChecks) (hs : sigOK () = true) (hx : x ≠ 1)
    {c : G} (hc : ∀ i < 9, c * psi u2 u1 b x (genV i) * c⁻¹ =
      psi u2 u1 b x (dec (nthN (autW 2) i)))
    (hff : ∀ n < 1953125, alphaW (autW 2) (dec n) = dec n → n = 0) :
    ∀ y ∈ PSub u2 u1 b, ∃ z ∈ PSub u2 u1 b, c * z * c⁻¹ * z⁻¹ = y := by
  have hconj : ∀ v : V9, c * psi u2 u1 b x v * c⁻¹ = psi u2 u1 b x (alphaW (autW 2) v) :=
    fun v => psi_alphaW H C hc v
  have hnorm : ∀ z ∈ PSub u2 u1 b, c * z * c⁻¹ ∈ PSub u2 u1 b := by
    intro z hz
    obtain ⟨n, -, rfl⟩ := mem_P_psi H C hz
    rw [hconj]
    exact psi_mem_P H _
  let f : PSub u2 u1 b → PSub u2 u1 b := fun z =>
    ⟨c * z * c⁻¹ * z⁻¹, mul_mem (hnorm z z.2) (inv_mem z.2)⟩
  have hinj : Function.Injective f := by
    intro z1 z2 h
    have h' : c * (z1 : G) * c⁻¹ * (z1 : G)⁻¹ = c * (z2 : G) * c⁻¹ * (z2 : G)⁻¹ :=
      congrArg Subtype.val h
    have hw : (z2 : G)⁻¹ * z1 ∈ PSub u2 u1 b := mul_mem (inv_mem z2.2) z1.2
    have hcw : c * ((z2 : G)⁻¹ * z1) * c⁻¹ = (z2 : G)⁻¹ * z1 := by
      have e : c * ((z2 : G)⁻¹ * z1) * c⁻¹ = (c * (z2 : G) * c⁻¹)⁻¹ * (c * z1 * c⁻¹) := by group
      rw [e]
      have e2 : c * (z1 : G) * c⁻¹ = c * (z2 : G) * c⁻¹ * (z2 : G)⁻¹ * z1 := by
        calc c * (z1 : G) * c⁻¹ = (c * z1 * c⁻¹ * (z1 : G)⁻¹) * z1 := by group
          _ = _ := by rw [h']
      rw [e2]
      group
    obtain ⟨n, hn, hwn⟩ := mem_P_psi H C hw
    rw [← hwn, hconj] at hcw
    have hred : (alphaW (autW 2) (dec n)).red := by unfold alphaW; exact mulV_red _ _
    have hdec : dec (enc (alphaW (autW 2) (dec n))) = alphaW (autW 2) (dec n) := dec_enc hred
    have hj := enc_lt hred
    have hnn : enc (alphaW (autW 2) (dec n)) = n := by
      apply psi_dec_inj H C hs hx hj hn
      rw [hdec]
      exact hcw
    have hfix : alphaW (autW 2) (dec n) = dec n := by rw [← hdec, hnn]
    have h0 := hff n hn hfix
    subst h0
    have e0 : psi u2 u1 b x (dec 0) = 1 := by simp [psi, nfR, dec, decR]
    rw [e0] at hwn
    apply Subtype.ext
    have : (z2 : G)⁻¹ * z1 = 1 := hwn.symm
    exact (inv_mul_eq_one.1 this).symm
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro y hy
  obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
  exact ⟨z, z.2, congrArg Subtype.val hz⟩

end CFSG.KC.MonPcFive
