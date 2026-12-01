module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Struct

/-!
# The shape of `M` with pivot `1` and Schur complement `−1`
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `V'`-part of `M f₀`. -/
@[expose] def cvec (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) : Fin n ⊕ Fin n → K :=
  fun i => (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (epsP n i) (.inr 0)

/-- `f₀`-coordinate of `M x`, `x ∈ V'`. -/
@[expose] def betaF (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (x : Fin n ⊕ Fin n → K) : K :=
  glv M (mk n 0 0 x) (.inr 0)

theorem glv_f0 (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1) :
    glv M (mk n 0 1 0) =
      mk n ((M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inl 0) (.inr 0)) 1
        (cvec M) := by
  rw [← mk_f0, mk_ext (glv M (f0 n))]
  have h1 : glv M (f0 n) (.inl 0) = (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inl 0) (.inr 0) :=
    glv_coord M (.inl 0) (.inr 0)
  have h2 : glv M (f0 n) (.inr 0) = 1 := by
    have := glv_coord M (.inr 0) (.inr 0)
    rw [hp] at this
    exact this
  have h3 : ∀ i, glv M (f0 n) (epsP n i) = cvec M i := fun i => glv_coord M (epsP n i) (.inr 0)
  rw [h1, h2]
  congr 1
  funext i
  exact h3 i

theorem glv_ext (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (hG : schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1)
    (x : Fin n ⊕ Fin n → K) (i : Fin n ⊕ Fin n) :
    glv M (mk n 0 0 x) (epsP n i) = - x i + betaF M x * cvec M i := by
  obtain ⟨h1, -⟩ := schur_key n (M : Matrix _ _ K) hp x
  have := h1 i
  rw [hG] at this
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_single_one,
    smul_eq_mul, Matrix.col_apply] at this
  have e1 : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ extV n x =
      glv M (mk n 0 0 x) := by rw [mk_extV]; rfl
  rw [e1] at this
  have e2 : betaF M x = glv M (mk n 0 0 x) (.inr 0) := rfl
  rw [e2]
  have e3 : cvec M i = (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (epsP n i) (.inr 0) := rfl
  rw [e3]
  linear_combination this

theorem minus_struct (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (hMi : M ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (hG : schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1) :
    (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inl 0) (.inr 0) =
        - StatedQuadPlus n K (cvec M) ∧
      ∀ x : Fin n ⊕ Fin n → K, glv M (mk n 0 0 x) =
        mk n (Bp (cvec M) x - StatedQuadPlus n K (cvec M) * betaF M x) (betaF M x)
          (-x + betaF M x • cvec M) := by
  have hf := glv_f0 M hp
  set m : K := (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inl 0) (.inr 0) with hm
  set c := cvec M with hc
  have hmq : m = - StatedQuadPlus n K c := by
    have h1 := quad_glv hMi (mk n 0 1 0)
    rw [hf, quad_mk, quad_mk] at h1
    simp at h1
    linear_combination h1
  refine ⟨hmq, fun x => ?_⟩
  have hx : glv M (mk n 0 0 x) = mk n (glv M (mk n 0 0 x) (.inl 0)) (betaF M x) (-x + betaF M x • c) := by
    conv_lhs => rw [mk_ext (glv M (mk n 0 0 x))]
    congr 1
    funext i
    rw [glv_ext M hp hG x i]
    simp [hc]
  have hB := Bp_glv hMi (mk n 0 1 0) (mk n 0 0 x)
  rw [hf, hx, Bp_mk, Bp_mk] at hB
  rw [hx]
  congr 1
  have hcc : Bp c c = 2 * StatedQuadPlus n K c := Bp_self c
  have e1 : Bp c (-x + betaF M x • c) = - Bp c x + betaF M x * (2 * StatedQuadPlus n K c) := by
    rw [Bp_add_right, Bp_neg_right, Bp_smul_right, hcc]
  rw [e1, hmq] at hB
  simp at hB
  linear_combination hB

end CFSG.LeanEval.Ore.Piv
