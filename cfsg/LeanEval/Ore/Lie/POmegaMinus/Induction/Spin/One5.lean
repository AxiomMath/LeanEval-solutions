module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One4
import TauCeti.Algebra.Group.Units.Basic

/-!
# `m = 1`, odd characteristic: a stabiliser element with trivial `Φ` lies in `Ω⁻₄`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
open CFSG.LeanEval.Ore.OmegaMinus.Base
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {b c : K} [Fact (Irreducible (fp b c))] [Invertible (2 : K)]

theorem sq_of_phi_aux {u : Kˣ} (h : squareClassHom u = 1) : ∃ t : K, (u : K) = t * t := by
  have h1 : u ∈ (squareClassHom (K := K)).ker := h
  rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h1
  exact h1

theorem qs_wvec_one : qs 1 K b c (wvec b c 1) = 1 := by
  rw [qs_apply]
  apply (alg_inj b c)
  rw [algQ_wvec]; simp

theorem odd_core (hsN : (qs 1 K b c).Nondegenerate) {s : Matrix.GeneralLinearGroup (Idx 1) K}
    (hs : IsStabGL b c s) (hls : toLinEquiv (Idx 1) K s ∈ orthogonalGroup (qs 1 K b c))
    (hΦ : detSpinorNorm hsN ⟨toLinEquiv (Idx 1) K s, hls⟩ = 1) : s ∈ OmegaM 1 K b c := by
  obtain ⟨θ, ε, hθ, hform⟩ := stabForm_gl b c hs
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    apply h2
    have := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this
  cases ε
  · -- rotation
    obtain ⟨ω, hω0, hω⟩ := h90 (θ := θ) hθ
    have hsω : sg b c ω ≠ 0 := fun h => hω0 (sg_eq_zero b c h)
    have hθω : θ = ω / sg b c ω := by rw [eq_div_iff hsω]; exact hω.symm
    have e := toLin_stab_false hω0 hθω hform
    have hΦ' : detSpinorNorm hsN (rf b c ω hω0 * rf b c 1 one_ne_zero) = 1 := by
      rw [← hΦ]; congr 1; exact Subtype.ext e.symm
    letI i1 : Invertible (qs 1 K b c (wvec b c ω)) := invertibleOfNonzero (wvec_ne hω0)
    letI i2 : Invertible (qs 1 K b c (wvec b c 1)) := invertibleOfNonzero (wvec_ne one_ne_zero)
    rw [map_mul] at hΦ'
    have r1 : detSpinorNorm hsN (rf b c ω hω0) =
        (-1, squareClassHom (unitOfInvertible (qs 1 K b c (wvec b c ω)))) := by
      unfold rf; exact detSpinorNorm_reflectionOrthogonal hsN _
    have r2 : detSpinorNorm hsN (rf b c 1 one_ne_zero) =
        (-1, squareClassHom (unitOfInvertible (qs 1 K b c (wvec b c 1)))) := by
      unfold rf; exact detSpinorNorm_reflectionOrthogonal hsN _
    rw [r1, r2] at hΦ'
    have hu1 : unitOfInvertible (qs 1 K b c (wvec b c 1)) = 1 := Units.ext (by simp [qs_wvec_one])
    rw [hu1, map_one] at hΦ'
    have hsq : squareClassHom (unitOfInvertible (qs 1 K b c (wvec b c ω))) = 1 := by
      have := congrArg Prod.snd hΦ'
      simpa using this
    obtain ⟨t, ht⟩ := sq_of_phi_aux hsq
    have ht0 : t ≠ 0 := by
      rintro rfl
      have := wvec_ne (b := b) (c := c) hω0
      apply this
      simpa using ht
    have hat : algebraMap K (F b c) t ≠ 0 := by simpa using ht0
    have hQt : qs 1 K b c (wvec b c ω) = t * t := by simpa using ht
    have hq' : ω * sg b c ω = algebraMap K (F b c) t * algebraMap K (F b c) t := by
      rw [← algQ_wvec ω, ← qs_apply, hQt, map_mul]
    refine rot_mem_omega (α := ω / algebraMap K (F b c) t) (div_ne_zero hω0 hat) ?_ ?_ hform
    · rw [map_div₀, sg_alg]; field_simp; first | linear_combination hq' | linear_combination -hq' | linear_combination (2 : F b c)⁻¹ * hq'
    · rw [hθω]; field_simp; first | linear_combination ω * hq' | linear_combination (-ω) * hq' | linear_combination hq' | linear_combination -hq'
  · -- reflection: impossible
    exfalso
    obtain ⟨ω, hω0, hω⟩ := h90 (θ := -θ) (by simpa using hθ)
    have hsω : sg b c ω ≠ 0 := fun h => hω0 (sg_eq_zero b c h)
    have hθω : θ = -(ω / sg b c ω) := by
      field_simp
      linear_combination hω
    have e := toLin_stab_true hω0 hθω hform hθ
    have hΦ' : detSpinorNorm hsN (rf b c ω hω0) = 1 := by
      rw [← hΦ]; congr 1; exact Subtype.ext e.symm
    letI i1 : Invertible (qs 1 K b c (wvec b c ω)) := invertibleOfNonzero (wvec_ne hω0)
    have r1 : detSpinorNorm hsN (rf b c ω hω0) =
        (-1, squareClassHom (unitOfInvertible (qs 1 K b c (wvec b c ω)))) := by
      unfold rf; exact detSpinorNorm_reflectionOrthogonal hsN _
    rw [r1] at hΦ'
    exact hneg (congrArg Prod.fst hΦ')

end CFSG.LeanEval.Ore.OmegaMinus
