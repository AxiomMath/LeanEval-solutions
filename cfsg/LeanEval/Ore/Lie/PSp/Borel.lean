module

public import LeanEval.Ore.Lie.PSp.Torus

/-!
# Borel unipotent radicals of `Sp_{2n}(K)`

Symplectic basis `e₁,…,eₙ,fₙ,…,f₁` (index `Sum.inl i = eᵢ`, `Sum.inr i = fᵢ`, ordered by `pos`).
`BorelU` / `BorelV` are the upper / lower unitriangular elements of `StatedSp n K`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpTorus

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- position of a basis vector in the ordering `e₁ < … < eₙ < fₙ < … < f₁`. -/
@[expose] def pos (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => (i : ℕ)) (fun i => 2 * n - 1 - (i : ℕ))

lemma pos_injective : Function.Injective (pos n) := by
  rintro (i | i) (j | j) h <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.2; have := j.2; omega
  · have := i.2; have := j.2; omega
  · exact congrArg Sum.inr (Fin.ext (by have := i.2; have := j.2; omega))

/-- upper unitriangular w.r.t. `pos` -/
@[expose] def IsUpUni (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  (∀ a b, pos n b < pos n a → M a b = 0) ∧ ∀ a, M a a = 1

/-- lower unitriangular w.r.t. `pos` -/
@[expose] def IsLoUni (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  (∀ a b, pos n a < pos n b → M a b = 0) ∧ ∀ a, M a a = 1

lemma IsUpUni.mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsUpUni M)
    (hN : IsUpUni N) : IsUpUni (M * N) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : pos n c < pos n a
    · rw [hM.1 a c h, zero_mul]
    · rw [hN.1 c b (by omega), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hM.2, hN.2, mul_one]
    · intro c _ hca
      rcases lt_or_gt_of_ne (fun h => hca (pos_injective h)) with h | h
      · rw [hM.1 a c h, zero_mul]
      · rw [hN.1 c a h, mul_zero]
    · simp

lemma IsLoUni.mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsLoUni M)
    (hN : IsLoUni N) : IsLoUni (M * N) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : pos n a < pos n c
    · rw [hM.1 a c h, zero_mul]
    · rw [hN.1 c b (by omega), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hM.2, hN.2, mul_one]
    · intro c _ hca
      rcases lt_or_gt_of_ne (fun h => hca (pos_injective h)) with h | h
      · rw [hN.1 c a h, mul_zero]
      · rw [hM.1 a c h, zero_mul]
    · simp

lemma IsUpUni.one : IsUpUni (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
  ⟨fun a b hab => Matrix.one_apply_ne (fun h => by subst h; omega), fun a => by simp⟩

lemma IsLoUni.one : IsLoUni (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
  ⟨fun a b hab => Matrix.one_apply_ne (fun h => by subst h; omega), fun a => by simp⟩

/-- every element of `StatedSp` satisfies the Gram relation -/
lemma isSp_of_mem (g : StatedSp n K) :
    IsSp (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  obtain ⟨g, hg⟩ := g
  show IsSp (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
  have hg' : g ∈ Subgroup.closure {A : GL (Fin n ⊕ Fin n) K |
      IsSp (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)} := hg
  refine Subgroup.closure_induction (G := GL (Fin n ⊕ Fin n) K)
    (p := fun x _ => IsSp (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))
    (fun x hx => hx) ?_ ?_ ?_ hg'
  · simp [IsSp]
  · intro x y _ _ hx hy
    exact hx.mul hy
  · intro x _ hx
    have h1 : (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
        ((x⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 := by
      rw [← Units.val_mul]; simp
    generalize (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = X at hx h1
    generalize ((x⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = Y at h1 ⊢
    unfold IsSp at *
    calc Yᵀ * Jm n K * Y = Yᵀ * (Xᵀ * Jm n K * X) * Y := by rw [hx]
      _ = (X * Y)ᵀ * Jm n K * (X * Y) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jm n K := by rw [h1]; simp


lemma inv_pred_of_finite {G : Type*} [Group G] [Finite G] (P : G → Prop) (h1 : P 1)
    (hm : ∀ a b, P a → P b → P (a * b)) {g : G} (hg : P g) : P g⁻¹ := by
  have hpow : ∀ k : ℕ, P (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hm _ _ ih hg
  have hpos := orderOf_pos g
  have : g * g ^ (orderOf g - 1) = 1 := by
    rw [← pow_succ' g (orderOf g - 1), Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_right this]
  exact hpow _

instance [Finite K] : Finite (StatedSp n K) := by
  have : Finite (GL (Fin n ⊕ Fin n) K) := inferInstance
  exact Subtype.finite

/-- Upper Borel unipotent radical. -/
@[expose] def BorelU (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (StatedSp n K) where
  carrier := {g | IsUpUni (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)}
  one_mem' := IsUpUni.one
  mul_mem' := fun {a b} ha hb => IsUpUni.mul ha hb
  inv_mem' := fun {g} hg => inv_pred_of_finite (fun g : StatedSp n K => IsUpUni (((g : StatedSp n K) :
    GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) IsUpUni.one
    (fun a b ha hb => IsUpUni.mul ha hb) hg

/-- Lower Borel unipotent radical. -/
@[expose] def BorelV (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (StatedSp n K) where
  carrier := {g | IsLoUni (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)}
  one_mem' := IsLoUni.one
  mul_mem' := fun {a b} ha hb => IsLoUni.mul ha hb
  inv_mem' := fun {g} hg => inv_pred_of_finite (fun g : StatedSp n K => IsLoUni (((g : StatedSp n K) :
    GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) IsLoUni.one
    (fun a b ha hb => IsLoUni.mul ha hb) hg

end CFSG.LeanEval.Ore.PSpTorus
