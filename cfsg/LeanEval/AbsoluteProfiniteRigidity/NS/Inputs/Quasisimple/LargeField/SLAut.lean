module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.PSL
public import CFSG.Adapters.SpecialLinearPerfect

/-!
# `SL_n(K)`, `n ≥ 3`: standard form of automorphisms and `sl_autCover`

Every automorphism of `SL_n(K)` is `conj g * slStd t σ ε` (lift the description of the automorphisms
of `PSL_n(K)`; `SL_n` is perfect, so a central-valued deviation is trivial), and
`AutCover (SL n K) M` follows from `A.sl_core` by `autCover_of_standard`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

/-- Automorphisms of `SL_n` inducing the identity on `PSL_n` are trivial (`n ≥ 3`). -/
theorem sl_aut_trivial_of_descend (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K]
    (β : MulAut (A.SL n K)) (h : descendAut n K β = 1) : β = 1 := by
  have hz : ∀ x : A.SL n K, x⁻¹ * β x ∈ Subgroup.center (A.SL n K) := by
    intro x
    have h1 : proj n K (β x) = proj n K x := by
      have := descendAut_proj n K β x
      rw [h] at this
      exact this.symm
    have h2 : proj n K (x⁻¹ * β x) = 1 := by
      rw [map_mul, map_inv, h1, inv_mul_cancel]
    have := proj_eq_one_iff.mp h2
    exact scalars_le_center n K this
  let φ : A.SL n K →* Subgroup.center (A.SL n K) :=
    MonoidHom.mk' (fun x => ⟨x⁻¹ * β x, hz x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hz x) y⁻¹
      show (x * y)⁻¹ * β (x * y) = (x⁻¹ * β x) * (y⁻¹ * β y)
      rw [map_mul, mul_inv_rev]
      calc y⁻¹ * x⁻¹ * (β x * β y) = y⁻¹ * (x⁻¹ * β x) * β y := by group
        _ = (y⁻¹ * (x⁻¹ * β x)) * β y := rfl
        _ = ((x⁻¹ * β x) * y⁻¹) * β y := by rw [hc]
        _ = (x⁻¹ * β x) * (y⁻¹ * β y) := by group)
  have htop : commutator (A.SL n K) = ⊤ :=
    CFSG.ClassicalModels.specialLinear_commutator_eq_top_of_three_le hn
  have hker : ∀ x : A.SL n K, φ x = 1 := by
    intro x
    have : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by rw [htop]; trivial)
    exact this
  apply MulEquiv.ext
  intro x
  have h1 := congrArg Subtype.val (hker x)
  have h2 : x⁻¹ * β x = 1 := h1
  show β x = x
  have := mul_eq_one_iff_eq_inv.mp h2
  exact (inv_injective this).symm

theorem sl_std_form (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (β : MulAut (A.SL n K)) : ∃ (g : A.SL n K) (t : Kˣ) (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧
      β = MulAut.conj g * A.slStd n K t σ ε := by
  obtain ⟨γ, ⟨t, σ, ε, hε, hγ⟩, h, hh⟩ := psl_std_form n hn K (descendAut n K β)
  obtain ⟨g, rfl⟩ := proj_surjective n K h
  refine ⟨g, t, σ, ε, hε, ?_⟩
  have hd : descendAut n K (MulAut.conj g * A.slStd n K t σ ε) = descendAut n K β := by
    rw [map_mul, A.descend_conj, A.descend_slStd, diag1_eq_diagOne, ← hγ, ← hh]
  have h1 : descendAut n K ((MulAut.conj g * A.slStd n K t σ ε)⁻¹ * β) = 1 := by
    rw [map_mul, map_inv, hd, inv_mul_cancel]
  have := sl_aut_trivial_of_descend n hn K _ h1
  exact (inv_mul_eq_one.mp this).symm

theorem sl_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (Matrix.SpecialLinearGroup (Fin n) K) M := by
  obtain ⟨K₀, M, h⟩ := A.sl_core
  refine ⟨K₀, M, fun n hn K _ _ hK => ?_⟩
  refine autCover_of_standard
    {γ : MulAut (A.SL n K) | ∃ (t : Kˣ) (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧ γ = A.slStd n K t σ ε}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, t, σ, ε, hε, e⟩ := sl_std_form n hn K β
    exact ⟨g, _, ⟨t, σ, ε, hε, rfl⟩, e⟩
  · choose t σ ε hε he using hγ
    obtain ⟨c, hc⟩ := h n hn K hK t σ ε hε
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, hx⟩ := hc g
    refine ⟨x, ?_⟩
    simpa [he] using hx

end NikolovSegal.Quasisimple.LargeField
