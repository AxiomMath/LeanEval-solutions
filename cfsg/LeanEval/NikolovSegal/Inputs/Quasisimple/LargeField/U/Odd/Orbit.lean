module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Embed
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Herm

/-!
# `UO = P⁻ P⁺ P⁻ · UH` (node `lfUO-orbit`)

Every `g ∈ UO` moves the anisotropic vector `c` to a norm-one vector `x`, and `x` is reached
from `c` by a product `l u l` of radical elements; the stabiliser of `c` is `UH`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the vector with coordinates `p` (on `e`), `z` (on `f`), `α` (on `c`) -/
@[expose] def mk3 (p z : ι → F) (α : F) : XO ι → F := Sum.elim (Sum.elim p z) (fun _ => α)

theorem cvec_eq : cvec F ι = mk3 0 0 1 := by
  ext a
  rcases a with (a | a) | a <;> simp [cvec, mk3, Pi.single_apply]

theorem uMat_mulVec (v : ι → F) (S : Matrix ι ι F) (p z : ι → F) (α : F) :
    uMat σ v S *ᵥ mk3 p z α = mk3 (p + α • v + S *ᵥ z) z (α - ∑ j, σ (v j) * z j) := by
  ext a
  rcases a with (a | a) | a <;>
    simp [uMat, mk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, sub_eq_add_neg, mul_comm, add_assoc, Finset.sum_neg_distrib] <;>
          ring

theorem lMat_mulVec (w : ι → F) (T : Matrix ι ι F) (p z : ι → F) (α : F) :
    lMat σ w T *ᵥ mk3 p z α = mk3 p (z + α • w + T *ᵥ p) (α - ∑ i, σ (w i) * p i) := by
  ext a
  rcases a with (a | a) | a <;>
    simp [lMat, mk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, sub_eq_add_neg, mul_comm, add_assoc, Finset.sum_neg_distrib] <;>
          ring

/-- the Hermitian norm of `mk3 p z α` -/
@[expose] def normO (σ : F ≃+* F) (p z : ι → F) (α : F) : F :=
  σ α * α + ∑ i, (σ (p i) * z i + σ (z i) * p i)

theorem norm_gc (g : UO σ ι) :
    ∃ p z α, UO.mat g *ᵥ cvec F ι = mk3 p z α ∧ normO σ p z α = 1 := by
  refine ⟨fun i => UO.mat g (Sum.inl (Sum.inl i)) (Sum.inr ()),
    fun i => UO.mat g (Sum.inl (Sum.inr i)) (Sum.inr ()), UO.mat g (Sum.inr ()) (Sum.inr ()), ?_,
        ?_⟩
  · ext a
    rcases a with (a | a) | a <;>
      simp [cvec, mk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
  · have hG := g.2.1
    change cj σ (UO.mat g) * GramO F ι * UO.mat g = GramO F ι at hG
    have := congrFun (congrFun hG (Sum.inr ())) (Sum.inr ())
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, cj_apply] at this
    simp [GramO, J, fromBlocks, Matrix.of_apply, Matrix.one_apply, Fintype.sum_sum_type,
      Matrix.mul_apply] at this
    simp only [normO]
    rw [← this]
    simp [Finset.sum_add_distrib, mul_comm, add_comm, add_left_comm, add_assoc]


theorem vvs_cj (hσ : ∀ x, σ (σ x) = x) (v : ι → F) : cj σ (vvs σ v) = vvs σ v := by
  ext i j
  simp [vvs, Matrix.vecMulVec_apply, hσ, mul_comm]

theorem exists_T (hσ : IsUnitaryInvolution σ) [LinearOrder ι] (w : ι → F) :
    ∃ T : Matrix ι ι F, T + cj σ T + vvs σ w = 0 := by
  obtain ⟨T, hT⟩ := exists_half hσ (-vvs σ w) (by rw [cj_neg, vvs_cj hσ.invol])
  exact ⟨T, by rw [hT]; abel⟩

theorem caseA (hσ : IsUnitaryInvolution σ) [LinearOrder ι] (p z : ι → F) (α : F) (hz : z ≠ 0)
    (hn : normO σ p z α = 1) :
    ∃ (T : Matrix ι ι F) (_ : T + cj σ T + vvs σ z = 0) (v : ι → F) (S : Matrix ι ι F)
      (_ : S + cj σ S + vvs σ v = 0),
      uMat σ v S *ᵥ (lMat σ z T *ᵥ cvec F ι) = mk3 p z α := by
  obtain ⟨T, hT⟩ := exists_T hσ z
  obtain ⟨j0, hj0⟩ : ∃ j0, z j0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  set v : ι → F := Pi.single j0 (σ ((1 - α) / z j0)) with hv
  have hvz : ∑ j, σ (v j) * z j = 1 - α := by
    rw [Finset.sum_eq_single j0]
    · simp [hv, hσ.invol, div_mul_cancel₀ _ hj0]
    · intro j _ hj; simp [hv, Pi.single_eq_of_ne hj]
    · simp
  have hzv : ∑ j, σ (z j) * v j = σ (1 - α) := by
    rw [← hvz, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, hσ.invol, mul_comm]
  set a : F := ∑ i, σ (z i) * p i with ha
  have hσa : σ a = ∑ i, σ (p i) * z i := by
    rw [ha, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, hσ.invol, mul_comm]
  have hn' : σ α * α + (σ a + a) = 1 := by
    rw [← hn, normO, hσa, ha, Finset.sum_add_distrib]
  obtain ⟨S, hS, hSz⟩ := exists_herm_solve hσ z (p - v) hz (-vvs σ v)
      (by rw [cj_neg, vvs_cj hσ.invol])
    (by
      have e1 : ∑ i, σ (z i) * (p - v) i = a - σ (1 - α) := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; rw [hzv]
      have e2 : ∀ i, ((-vvs σ v) *ᵥ z) i = - (v i * (1 - α)) := fun i => by
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, vvs, Matrix.vecMulVec_apply,
            neg_mul]
        rw [Finset.sum_neg_distrib]
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [show (∑ j, σ (v j) * z j) = 1 - α from hvz]
      have e3 : ∑ i, σ (z i) * ((-vvs σ v) *ᵥ z) i = - (σ (1 - α) * (1 - α)) := by
        simp only [e2, mul_neg, Finset.sum_neg_distrib]
        rw [show ∑ i, σ (z i) * (v i * (1 - α)) = (∑ i, σ (z i) * v i) * (1 - α) by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring, hzv]
      rw [e1, e3]
      simp only [map_sub, map_one, hσ.invol]
      linear_combination hn')
  refine ⟨T, hT, v, S, by rw [hS]; abel, ?_⟩
  have h1 : lMat σ z T *ᵥ cvec F ι = mk3 0 z 1 := by
    rw [cvec_eq, lMat_mulVec]; simp
  rw [h1, uMat_mulVec]
  have : (0 : ι → F) + (1 : F) • v + S *ᵥ z = p := by
    rw [hSz]; simp
  rw [this, hvz]
  congr 1
  ring


theorem caseB (hσ : IsUnitaryInvolution σ) [Nonempty ι] (p : ι → F) (α : F)
    (hn : normO σ p 0 α = 1) :
    ∃ (w : ι → F) (T : Matrix ι ι F) (_ : T + cj σ T + vvs σ w = 0),
      (0 : ι → F) + α • w + T *ᵥ p ≠ 0 := by
  classical
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hα : α ≠ 0 := by
    intro h0
    simp [normO, h0] at hn
  obtain ⟨t₁, ht₁⟩ := hσ.trace_surj (-1 : F) (by simp)
  obtain ⟨ω, hω0, hω⟩ := hσ.exists_traceZero
  have key : ∀ t : F, t + σ t = -1 →
      ∃ (T : Matrix ι ι F) (_ : T + cj σ T + vvs σ (Pi.single j0 (1 : F)) = 0),
        (0 : ι → F) + α • (Pi.single j0 (1 : F) : ι → F) + T *ᵥ p = Pi.single j0 (α + t * p j0) :=
            by
    intro t ht
    refine ⟨Matrix.of fun i j => if i = j0 ∧ j = j0 then t else 0, ?_, ?_⟩
    · ext i j
      by_cases hi : i = j0 <;> by_cases hj : j = j0 <;>
        simp [vvs, Matrix.vecMulVec_apply, Pi.single_apply, hi, hj, ht] <;> linear_combination ht
    · ext i
      by_cases hi : i = j0
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hi]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hi]
  have hne : ∀ x : F, x ≠ 0 → (Pi.single j0 x : ι → F) ≠ 0 := fun x hx h => by
    have := congrFun h j0
    simp at this
    exact hx this
  by_cases hp : α + t₁ * p j0 = 0
  · -- use the shifted `t₂ = t₁ + ω`
    have h2 : α + (t₁ + ω) * p j0 ≠ 0 := by
      intro h
      have h3 : ω * p j0 = 0 := by linear_combination h - hp
      have h4 : p j0 = 0 := (mul_eq_zero.1 h3).resolve_left hω0
      rw [h4] at hp
      exact hα (by simpa using hp)
    obtain ⟨T, hT, hv⟩ := key (t₁ + ω) (by rw [map_add]; linear_combination ht₁ + hω)
    exact ⟨_, T, hT, by rw [hv]; exact hne _ h2⟩
  · obtain ⟨T, hT, hv⟩ := key t₁ ht₁
    exact ⟨_, T, hT, by rw [hv]; exact hne _ hp⟩


/-- the Hermitian form `y* G y` -/
@[expose] def Nform (F : Type*) [Field F] (σ : F ≃+* F) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (y : XO ι → F) : F := ∑ a, σ (y a) * (GramO F ι *ᵥ y) a

theorem Nform_mk3 (p z : ι → F) (α : F) : Nform F σ ι (mk3 p z α) = normO σ p z α := by
  simp [Nform, normO, GramO, J, mk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks,
    Matrix.of_apply, Matrix.one_apply, Finset.sum_add_distrib, mul_comm, add_comm, add_left_comm,
    add_assoc]

theorem Nform_mulVec (g : UO σ ι) (y : XO ι → F) :
    Nform F σ ι (UO.mat g *ᵥ y) = Nform F σ ι y := by
  have hG := g.2.1
  change cj σ (UO.mat g) * GramO F ι * UO.mat g = GramO F ι at hG
  have h1 : (fun a => σ ((UO.mat g *ᵥ y) a)) = (fun a => σ (y a)) ᵥ* cj σ (UO.mat g) := by
    ext a
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, map_sum, cj_apply, mul_comm]
  unfold Nform
  change dotProduct (fun a => σ ((UO.mat g *ᵥ y) a)) (GramO F ι *ᵥ (UO.mat g *ᵥ y)) = dotProduct _ _
  rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG]

theorem lU_zero (hσ : ∀ x, σ (σ x) = x) :
    lU hσ (0 : ι → F) 0 (by simp [vvs, cj_zero]) = 1 := by
  apply UO.ext_mat
  rw [lU_mat, UO.mat_one]
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [lMat, colV, rowV, fromBlocks, Matrix.one_apply, Matrix.of_apply]

theorem lU_inv (hσ : ∀ x, σ (σ x) = x) (w : ι → F) (T : Matrix ι ι F)
    (h : T + cj σ T + vvs σ w = 0) :
    ∃ h' : (-T - vvs σ w) + cj σ (-T - vvs σ w) + vvs σ (-w) = 0,
      (lU hσ w T h)⁻¹ = lU hσ (-w) (-T - vvs σ w) h' := by
  have h' : (-T - vvs σ w) + cj σ (-T - vvs σ w) + vvs σ (-w) = 0 := by
    have e : vvs σ (-w) = vvs σ w := by
      ext i j; simp [vvs, Matrix.vecMulVec_apply]
    rw [e, cj_sub, cj_neg, vvs_cj hσ]
    rw [show -T - vvs σ w + (-cj σ T - vvs σ w) + vvs σ w = -(T + cj σ T + vvs σ w) by abel, h,
        neg_zero]
  refine ⟨h', ?_⟩
  rw [inv_eq_iff_mul_eq_one]
  apply UO.ext_mat
  rw [UO.mat_mul, lU_mat, lU_mat, lMat_mul, UO.mat_one]
  have e1 : w + -w = 0 := add_neg_cancel w
  have e2 : T + (-T - vvs σ w) - Matrix.vecMulVec w (fun j => σ ((-w) j)) = 0 := by
    ext i j; simp [vvs, Matrix.vecMulVec_apply]; ring
  rw [e1, e2]
  have := congrArg UO.mat (lU_zero (ι := ι) (F := F) hσ)
  rw [lU_mat, UO.mat_one] at this
  exact this


theorem norm_mulVec_mk3 (g : UO σ ι) (p z : ι → F) (α : F) (p' z' : ι → F) (α' : F)
    (h : UO.mat g *ᵥ mk3 p z α = mk3 p' z' α') : normO σ p' z' α' = normO σ p z α := by
  rw [← Nform_mk3, ← Nform_mk3, ← h, Nform_mulVec]

theorem stab_of_same (g r : UO σ ι) (h : UO.mat g *ᵥ cvec F ι = UO.mat r *ᵥ cvec F ι) :
    ∃ k : UH σ ι, g = r * eps σ ι k := by
  have : UO.mat (r⁻¹ * g) *ᵥ cvec F ι = cvec F ι := by
    rw [UO.mat_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, ← UO.mat_mul, inv_mul_cancel,
      UO.mat_one, Matrix.one_mulVec]
  obtain ⟨k, hk⟩ := stab_eq_eps _ this
  exact ⟨k, by rw [← hk]; group⟩

theorem decomp (hσ : IsUnitaryInvolution σ) [LinearOrder ι] [Nonempty ι] (g : UO σ ι) :
    ∃ (w₁ : ι → F) (T₁ : Matrix ι ι F) (h₁ : T₁ + cj σ T₁ + vvs σ w₁ = 0) (v : ι → F)
      (S : Matrix ι ι F) (h₂ : S + cj σ S + vvs σ v = 0) (w₂ : ι → F) (T₂ : Matrix ι ι F)
      (h₃ : T₂ + cj σ T₂ + vvs σ w₂ = 0) (k : UH σ ι),
      g = lU hσ.invol w₁ T₁ h₁ * uU hσ.invol v S h₂ * lU hσ.invol w₂ T₂ h₃ * eps σ ι k := by
  obtain ⟨p, z, α, hx, hn⟩ := norm_gc g
  by_cases hz : z = 0
  · subst hz
    obtain ⟨w, T, hT, hne⟩ := caseB hσ p α hn
    set l' := lU hσ.invol w T hT with hl'
    have hx' : UO.mat l' *ᵥ mk3 p 0 α = mk3 p ((0 : ι → F) + α • w + T *ᵥ p)
        (α - ∑ i, σ (w i) * p i) :=
      lMat_mulVec w T p 0 α
    have hn' := norm_mulVec_mk3 l' _ _ _ _ _ _ hx'
    obtain ⟨T₂, hT₂, v, S, hS, hA⟩ := caseA hσ p ((0 : ι → F) + α • w + T *ᵥ p)
        (α - ∑ i, σ (w i) * p i) hne
      (hn'.trans hn)
    obtain ⟨hinv, hinv_eq⟩ := lU_inv hσ.invol w T hT
    set r := uU hσ.invol v S hS * lU hσ.invol _ T₂ hT₂ with hr
    have hrc : UO.mat r *ᵥ cvec F ι = mk3 p ((0 : ι → F) + α • w + T *ᵥ p) (α - ∑ i, σ (w i) * p i)
        := by
      rw [hr, UO.mat_mul, ← Matrix.mulVec_mulVec]
      exact hA
    have : UO.mat g *ᵥ cvec F ι = UO.mat (l'⁻¹ * r) *ᵥ cvec F ι := by
      rw [UO.mat_mul, ← Matrix.mulVec_mulVec, hrc, ← hx', ← hx, Matrix.mulVec_mulVec, ← UO.mat_mul,
        inv_mul_cancel, UO.mat_one, Matrix.one_mulVec]
    obtain ⟨k, hk⟩ := stab_of_same g _ this
    refine ⟨-w, -T - vvs σ w, hinv, v, S, hS, _, T₂, hT₂, k, ?_⟩
    rw [hk, hr, ← hinv_eq, hl']
    simp only [mul_assoc]
  · obtain ⟨T, hT, v, S, hS, hA⟩ := caseA hσ p z α hz hn
    set r := uU hσ.invol v S hS * lU hσ.invol z T hT with hr
    have hrc : UO.mat r *ᵥ cvec F ι = mk3 p z α := by
      rw [hr, UO.mat_mul, ← Matrix.mulVec_mulVec]
      exact hA
    have : UO.mat g *ᵥ cvec F ι = UO.mat r *ᵥ cvec F ι := by rw [hrc, hx]
    obtain ⟨k, hk⟩ := stab_of_same g _ this
    refine ⟨0, 0, by simp [vvs, cj_zero], v, S, hS, z, T, hT, k, ?_⟩
    rw [hk, hr, lU_zero, one_mul]

end NikolovSegal.Quasisimple.LargeField.UO
