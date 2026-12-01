module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One5

/-!
# `m = 1`, characteristic 2: a stabiliser element with trivial Dickson invariant lies in `Ω⁻₄`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.RankThree.OrthogonalInvolutions
open CFSG.LeanEval.Ore.OmegaMinus.Base
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {b c : K} [Fact (Irreducible (fp b c))] [CharP K 2]

theorem dickson_rf (hsP : (polarBilin (qs 1 K b c)).Nondegenerate) (ω : F b c) (hω : ω ≠ 0) :
    dicksonHom (qs 1 K b c) hsP (rf b c ω hω) = Multiplicative.ofAdd (1 : ZMod 2) := by
  letI : Invertible (qs 1 K b c (wvec b c ω)) := invertibleOfNonzero (wvec_ne hω)
  unfold rf
  rw [dicksonHom_apply, coe_reflectionOrthogonal, finrank_commSpace_reflection hsP]
  simp

theorem even_core (hsP : (polarBilin (qs 1 K b c)).Nondegenerate) {s : Matrix.GeneralLinearGroup (Idx 1) K}
    (hs : IsStabGL b c s) (hls : toLinEquiv (Idx 1) K s ∈ orthogonalGroup (qs 1 K b c))
    (hD : dicksonHom (qs 1 K b c) hsP ⟨toLinEquiv (Idx 1) K s, hls⟩ = 1) : s ∈ OmegaM 1 K b c := by
  obtain ⟨θ, ε, hθ, hform⟩ := stabForm_gl b c hs
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2F : (2 : F b c) = 0 := by
    have := congrArg (algebraMap K (F b c)) h2K
    simpa only [map_ofNat, map_zero] using this
  haveI : CharP (F b c) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2F
  cases ε
  · obtain ⟨α, hα⟩ := isSquare_of_charTwo' (R := F b c) θ
    have hα0 : α ≠ 0 := by rintro rfl; apply h0; rw [hα]; ring
    have hn : α * sg b c α = 1 := by
      have hsq : (α * sg b c α) ^ 2 = 1 := by
        have : (α * sg b c α) ^ 2 = θ * sg b c θ := by
          have e : θ * sg b c θ = (α * α) * (sg b c α * sg b c α) := by rw [hα, map_mul]
          rw [e]; ring
        rw [this, hθ]
      have : (α * sg b c α - 1) ^ 2 = 0 := by
        have e : (α * sg b c α - 1) ^ 2 = (α * sg b c α) ^ 2 + 1 - 2 * (α * sg b c α) := by ring
        rw [e, hsq]; linear_combination (1 - α * sg b c α) * h2F
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
    exact rot_mem_omega hα0 hn (by rw [hα]; ring) hform
  · exfalso
    obtain ⟨ω, hω0, hω⟩ := h90 (θ := -θ) (by simpa using hθ)
    have hsω : sg b c ω ≠ 0 := fun h => hω0 (sg_eq_zero b c h)
    have hθω : θ = -(ω / sg b c ω) := by
      field_simp
      linear_combination hω
    have e := toLin_stab_true hω0 hθω hform hθ
    have h1 : dicksonHom (qs 1 K b c) hsP (rf b c ω hω0) = 1 := by
      rw [← hD]; congr 1; exact Subtype.ext e.symm
    rw [dickson_rf hsP ω hω0] at h1
    have := Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm)
    exact one_ne_zero this

end CFSG.LeanEval.Ore.OmegaMinus
