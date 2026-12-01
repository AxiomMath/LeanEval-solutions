module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.StdForm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Hilbert90
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers

/-!
# `AutCover` for the even special unitary group `UH` (node `lfU-autcover`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary CFSG.LieType.BorelTits
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem uh_std_form (hK : Nat.card K = (p ^ f) ^ 2) {m : ℕ} (hm : 1 ≤ m)
    (β : MulAut (UH (unitaryInvolution K p f) (Fin (m + 1)))) :
    ∃ (g : UH (unitaryInvolution K p f) (Fin (m + 1)))
      (π : StdPar (unitaryInvolution K p f)),
      β = MulAut.conj g * stdAut' (isUnitaryInvolution_unitaryInvolution hK) π := by
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  obtain ⟨M, hM, φ, hφ, rfl⟩ := uh_aut_form hK (k := m + 1) (by omega) (by
    intro h; have := congrArg Prod.fst h; simp at this; omega) β
  obtain ⟨g, u, hMg⟩ := gu_decomp hσ M hM
  refine ⟨g, ⟨u, φ, hφ⟩, ?_⟩
  subst hMg
  ext1 x
  apply Subtype.ext
  rw [MulAut.mul_apply, MulAut.conj_apply, uhAut_val]
  have h1 : ((stdAut' hσ ⟨u, φ, hφ⟩ x : UH (unitaryInvolution K p f) (Fin (m + 1))) :
      GL (Fin (m + 1) ⊕ Fin (m + 1)) K) =
      leviGL (unitaryInvolution K p f) (dU u : GL (Fin (m + 1)) K) * glMap φ (x : GL _ K) *
        (leviGL (unitaryInvolution K p f) (dU u : GL (Fin (m + 1)) K))⁻¹ := rfl
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h1]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]

theorem uh_autCover : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p],
    ∀ (hK : Nat.card K = (p ^ f) ^ 2), K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    AutCover (UH (unitaryInvolution K p f) (Fin (m + 1))) L := by
  obtain ⟨K₀, L, h⟩ := uh_pcov
  refine ⟨K₀, L, fun K _ _ p f _ _ hK hK₀ m hm => ?_⟩
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  have hP := h K (unitaryInvolution K p f) hσ hK₀ m hm
  refine autCover_of_standard (Set.range (stdAut' hσ)) (fun β => ?_) L (fun γ hγ => ?_)
  · obtain ⟨g, π, hβ⟩ := uh_std_form hK (by omega) β
    exact ⟨g, _, ⟨π, rfl⟩, hβ⟩
  · choose π hπ using hγ
    obtain ⟨c, hc⟩ := hP π
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, -, hx⟩ := hc g trivial
    refine ⟨x, ?_⟩
    simpa [← hπ] using hx

end NikolovSegal.Quasisimple.LargeField.U
